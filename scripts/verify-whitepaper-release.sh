#!/usr/bin/env bash
# Verify what readers receive from GitHub Releases before deploying Pages.
set -euo pipefail
tag="${1:?usage: verify-whitepaper-release.sh TAG DIRECTORY}"
directory="${2:?usage: verify-whitepaper-release.sh TAG DIRECTORY}"
: "${GITHUB_SERVER_URL:?}"
: "${GITHUB_REPOSITORY:?}"
: "${GITHUB_SHA:?}"
base="$GITHUB_SERVER_URL/$GITHUB_REPOSITORY/releases/download/$tag"
tag_ref="refs/tags/$tag"
temporary=$(mktemp -d)
trap 'rm -rf -- "$temporary"' EXIT

verify_release() {
  local nonce=$1 name expected actual
  for name in assemblyp1-white-paper.pdf assemblyp1-arxiv-source.zip assemblyp1-white-paper.json; do
    expected="$directory/$name"
    if [[ "$name" == assemblyp1-white-paper.pdf ]]; then
      expected="$directory/main.pdf"
    fi
    if ! curl --fail --location --silent --show-error --max-time 15 \
      --output "$temporary/$name" "$base/$name?verify=$GITHUB_SHA-$nonce"; then
      return 1
    fi
    if ! cmp -s "$expected" "$temporary/$name"; then
      printf 'Public release asset differs from its build artifact: %s\n' "$name" >&2
      return 1
    fi
  done
  actual=$(git ls-remote origin "$tag_ref" "${tag_ref}^{}" | awk -v ref="$tag_ref" '
    $2 == ref      { tag = $1 }
    $2 == ref"^{}" { peeled = $1 }
    END             { print (peeled == "" ? tag : peeled) }
  ') || return 1
  if [[ "$actual" != "$GITHUB_SHA" ]]; then
    printf 'Release tag %s resolves to %s. Expected %s.\n' "$tag" "${actual:-no commit}" "$GITHUB_SHA" >&2
    return 1
  fi
}

started=$(date +%s)
for attempt in {1..5}; do
  if verify_release "$started-$attempt"; then
    printf 'Verified public PDF, LaTeX ZIP, build record and tag %s at %s.\n' "$tag" "$GITHUB_SHA"
    exit 0
  fi
  if (( attempt < 5 )); then
    sleep 10
  fi
done
exit 1
