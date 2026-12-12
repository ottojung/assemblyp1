#!/usr/bin/env bash
# Confirm the public release tag identifies the revision being published.
set -euo pipefail
tag="${1:?usage: verify-whitepaper-tag.sh TAG}"
: "${GITHUB_SHA:?}"
tag_ref="refs/tags/$tag"
refs=$(git ls-remote origin "$tag_ref" "${tag_ref}^{}")
read -r remote_tag peeled <<< "$(awk -v ref="$tag_ref" '
  $2 == ref      { tag = $1 }
  $2 == ref"^{}" { peeled = $1 }
  END             { print tag, peeled }
' <<< "$refs")"
actual=${peeled:-$remote_tag}
if [[ "$actual" != "$GITHUB_SHA" ]]; then
  printf 'Release tag %s resolves to %s. Expected %s.\n' "$tag" "${actual:-no commit}" "$GITHUB_SHA" >&2
  exit 1
fi
if [[ "$tag" == paper-v* ]]; then
  verified_tag=$(git rev-parse --verify "$tag_ref^{tag}")
  if [[ "$remote_tag" != "$verified_tag" ]]; then
    printf 'Public tag %s has object %s. Expected verified tag object %s.\n' \
      "$tag" "$remote_tag" "$verified_tag" >&2
    exit 1
  fi
fi
