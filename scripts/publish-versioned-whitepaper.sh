#!/usr/bin/env bash
# Create or resume the draft for a signed paper edition.
set -euo pipefail
usage='usage: publish-versioned-whitepaper.sh TAG DIRECTORY'
tag="${1:?$usage}"
directory="${2:?$usage}"
: "${GH_TOKEN:?}"
: "${GITHUB_REPOSITORY:?}"
script_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)

title="The Most Likely Genome ($tag)"
notes='Versioned manuscript with standalone LaTeX source and a build record containing the source commit and checksums of both assets. For assumptions and theorem evidence, see docs/verification.md.'
releases="repos/$GITHUB_REPOSITORY/releases"

find_release() {
  # The release-by-tag REST endpoint only returns published releases.
  gh api --method GET --paginate "$releases" -f per_page=100 |
    jq -ces --arg tag "$tag" '
      [.[][] | select(.tag_name == $tag)]
      | if length <= 1 then .[0] // {} else error("multiple releases for " + $tag) end
    '
}

owned_draft() {
  jq -e --arg tag "$tag" --arg title "$title" --arg notes "$notes" '
    .tag_name == $tag and .draft == true and .prerelease == false
    and .name == $title and .body == $notes
    and all(.assets[]; .name == "assemblyp1-white-paper.pdf"
        or .name == "assemblyp1-arxiv-source.zip" or .name == "assemblyp1-white-paper.json")
  ' <<<"$1" >/dev/null
}

asset_matches() {
  local asset=$1 checksum
  checksum=$(sha256sum < "$asset") || return 1
  jq -e --arg name "${asset##*/}" --arg digest "sha256:${checksum%% *}" '
    any(.assets[]; .name == $name and .state == "uploaded" and .digest == $digest)
  ' <<<"$release" >/dev/null
}

bash "$script_dir/verify-whitepaper-tag.sh" "$tag"
release=$(find_release)
if jq -e '.draft == false' <<<"$release" >/dev/null; then
  printf 'Edition %s is already published. Checking its public assets next.\n' "$tag"
  exit 0
fi

pdf="$directory/assemblyp1-white-paper.pdf"
source="$directory/assemblyp1-arxiv-source.zip"
record="$directory/assemblyp1-white-paper.json"
test -s "$directory/main.pdf" && test -s "$source" && test -s "$record" || {
  printf 'Versioned paper build is missing a required asset.\n' >&2
  exit 1
}
cp "$directory/main.pdf" "$pdf"

if [[ "$release" == '{}' ]]; then
  gh release create "$tag" --repo "$GITHUB_REPOSITORY" --draft --verify-tag \
    --title "$title" --notes "$notes"
  release=$(find_release)
fi
if ! owned_draft "$release"; then
  printf 'Release %s is not the expected workflow draft.\n' "$tag" >&2
  exit 1
fi
release_id=$(jq -er '.id | numbers' <<<"$release")

assets=("$pdf" "$source" "$record")
upload=()
for asset in "${assets[@]}"; do
  if ! asset_matches "$asset"; then
    upload+=("$asset")
  fi
done
if (( ${#upload[@]} )); then
  gh release upload "$tag" "${upload[@]}" --clobber --repo "$GITHUB_REPOSITORY"
fi

release=$(gh api "$releases/$release_id")
if ! owned_draft "$release" || ! jq -e '.assets | length == 3' <<<"$release" >/dev/null; then
  printf 'Draft %s must contain exactly the three manuscript assets.\n' "$tag" >&2
  exit 1
fi
for asset in "${assets[@]}"; do
  if ! asset_matches "$asset"; then
    printf 'Draft %s is missing the verified asset %s.\n' "$tag" "${asset##*/}" >&2
    exit 1
  fi
done
bash "$script_dir/verify-whitepaper-tag.sh" "$tag"
gh api --method PATCH "$releases/$release_id" -F draft=false --jq .html_url
