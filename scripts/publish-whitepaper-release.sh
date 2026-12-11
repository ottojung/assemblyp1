#!/usr/bin/env bash
# Publish the built white paper under a stable, intentionally moving Release tag.
set -euo pipefail
usage="usage: publish-whitepaper-release.sh path/to/main.pdf path/to/assemblyp1-arxiv-source.zip path/to/assemblyp1-white-paper.json"
pdf="${1:?$usage}"
source_zip="${2:?$usage}"
build_record="${3:?$usage}"
test -s "$source_zip"
test "$(basename "$source_zip")" = "assemblyp1-arxiv-source.zip"
test -s "$build_record"
test "$(basename "$build_record")" = "assemblyp1-white-paper.json"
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
if gh release view "$tag" --repo "$GITHUB_REPOSITORY" >/dev/null 2>&1; then
  existing_assets=$(gh api "$release_endpoint" --jq '.assets')
  upload=()
  for asset in "$asset_path" "$source_zip" "$build_record"; do
    checksum=$(sha256sum < "$asset")
    digest="sha256:${checksum%% *}"
    if ! jq -e --arg name "${asset##*/}" --arg digest "$digest" \
      'any(.[]; .name == $name and .state == "uploaded" and .digest == $digest)' \
      <<<"$existing_assets" >/dev/null; then
      upload+=("$asset")
    fi
  done
  # --clobber deletes a named asset before uploading its replacement.
  if (( ${#upload[@]} )); then
    gh release upload "$tag" "${upload[@]}" --clobber --repo "$GITHUB_REPOSITORY"
  fi
  gh release edit "$tag" --title "$title" --notes "$notes" --repo "$GITHUB_REPOSITORY"
  # Remove the old main.pdf asset from the initial rollout, if present.
  if jq -e 'any(.[]; .name == "main.pdf")' <<<"$existing_assets" >/dev/null; then
    gh release delete-asset "$tag" main.pdf --yes --repo "$GITHUB_REPOSITORY"
  fi
else
  gh release create "$tag" "$asset_path" "$source_zip" "$build_record" \
    --target "$GITHUB_SHA" --title "$title" --notes "$notes" \
    --latest=false --repo "$GITHUB_REPOSITORY"
fi
# Align the tag even when it existed before the Release was created.
gh api --method PATCH "repos/${GITHUB_REPOSITORY}/git/refs/tags/${tag}" \
  -f sha="$GITHUB_SHA" -F force=true >/dev/null
gh api "$release_endpoint" \
  --jq '.assets[] | select(.name == "assemblyp1-white-paper.pdf") | .browser_download_url'
