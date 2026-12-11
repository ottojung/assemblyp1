#!/usr/bin/env bash
# Confirm the public release tag resolves to the revision being published.
set -euo pipefail
tag="${1:?usage: verify-whitepaper-tag.sh TAG}"
: "${GITHUB_SHA:?}"
tag_ref="refs/tags/$tag"
actual=$(git ls-remote origin "$tag_ref" "${tag_ref}^{}" | awk -v ref="$tag_ref" '
  $2 == ref      { tag = $1 }
  $2 == ref"^{}" { peeled = $1 }
  END             { print (peeled == "" ? tag : peeled) }
')
if [[ "$actual" != "$GITHUB_SHA" ]]; then
  printf 'Release tag %s resolves to %s. Expected %s.\n' "$tag" "${actual:-no commit}" "$GITHUB_SHA" >&2
  exit 1
fi
