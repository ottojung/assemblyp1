#!/usr/bin/env bash
# Publish the built white paper under a stable, intentionally moving Release tag.
set -euo pipefail
directory="${1:?usage: publish-whitepaper-release.sh DIRECTORY}"
script_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
pdf="$directory/main.pdf"
source_zip="$directory/assemblyp1-arxiv-source.zip"
build_record="$directory/assemblyp1-white-paper.json"
test -s "$source_zip"
test -s "$build_record"
: "${GH_TOKEN:?}"
: "${GITHUB_REPOSITORY:?}"
: "${GITHUB_SHA:?}"
test -s "$pdf"
test "$(head -c 5 "$pdf")" = "%PDF-"
tag="whitepaper-latest"
asset_name="assemblyp1-white-paper.pdf"
title="AssemblyP1 white paper (current main)"
# GitHub uses the actual basename as the URL; hash suffixes are labels only.
asset_path="$(dirname "$pdf")/$asset_name"
cp "$pdf" "$asset_path"
notes="Automatically compiled from main and updated after successful document builds. The build record gives the source commit and SHA-256 checksums of the PDF and LaTeX source ZIP. Repository: https://github.com/${GITHUB_REPOSITORY}"
release_endpoint="repos/${GITHUB_REPOSITORY}/releases/tags/${tag}"
assets=("$asset_path" "$source_zip" "$build_record")

asset_matches() {
  local asset=$1 checksum
  checksum=$(sha256sum < "$asset") || return 1
  jq -e --arg name "${asset##*/}" --arg digest "sha256:${checksum%% *}" \
    'any(.assets[]; .name == $name and .state == "uploaded" and .digest == $digest)' \
    <<<"$release" >/dev/null
}

if gh release view "$tag" --repo "$GITHUB_REPOSITORY" >/dev/null 2>&1; then
  release=$(gh api "$release_endpoint")
  upload=()
  for asset in "${assets[@]}"; do
    if ! asset_matches "$asset"; then
      upload+=("$asset")
    fi
  done
  # --clobber deletes a named asset before uploading its replacement.
  if (( ${#upload[@]} )); then
    gh release upload "$tag" "${upload[@]}" --clobber --repo "$GITHUB_REPOSITORY"
  fi
  gh release edit "$tag" --title "$title" --notes "$notes" --repo "$GITHUB_REPOSITORY"
  # Remove the old main.pdf asset from the initial rollout, if present.
  if jq -e 'any(.assets[]; .name == "main.pdf")' <<<"$release" >/dev/null; then
    gh release delete-asset "$tag" main.pdf --yes --repo "$GITHUB_REPOSITORY"
  fi
else
  gh release create "$tag" "${assets[@]}" \
    --target "$GITHUB_SHA" --title "$title" --notes "$notes" \
    --latest=false --repo "$GITHUB_REPOSITORY"
fi

# Read back what GitHub stored before retargeting an existing rolling tag.
release=$(gh api "$release_endpoint")
for asset in "${assets[@]}"; do
  if ! asset_matches "$asset"; then
    printf 'Rolling release is missing the verified asset %s.\n' "${asset##*/}" >&2
    exit 1
  fi
done
pdf_url=$(jq -er --arg name "$asset_name" \
  '.assets[] | select(.name == $name) | .browser_download_url | strings' <<<"$release")
bash "$script_dir/verify-whitepaper-release.sh" "$tag" "$directory" --assets-only
revision=$(gh api --method PATCH "repos/${GITHUB_REPOSITORY}/git/refs/tags/${tag}" \
  -f sha="$GITHUB_SHA" -F force=true --jq '.object.sha')
if [[ "$revision" != "$GITHUB_SHA" ]]; then
  printf 'Rolling release tag points to %s. Expected %s.\n' "${revision:-no commit}" "$GITHUB_SHA" >&2
  exit 1
fi
printf '%s\n' "$pdf_url"
