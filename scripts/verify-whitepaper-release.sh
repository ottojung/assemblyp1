#!/usr/bin/env bash
# Verify what readers receive from GitHub Releases before deploying Pages.
set -euo pipefail
usage='usage: verify-whitepaper-release.sh TAG DIRECTORY [--assets-only]'
tag="${1:?$usage}"
directory="${2:?$usage}"
mode="${3:-}"
if [[ -n "$mode" && "$mode" != --assets-only ]]; then
  printf '%s\n' "$usage" >&2
  exit 2
fi
: "${GITHUB_SERVER_URL:?}"
: "${GITHUB_REPOSITORY:?}"
: "${GITHUB_SHA:?}"
base="$GITHUB_SERVER_URL/$GITHUB_REPOSITORY/releases/download/$tag"
script_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
temporary=$(mktemp -d)
trap 'rm -rf -- "$temporary"' EXIT

verify_release() {
  local nonce=$1 name expected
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
  if [[ "$mode" != --assets-only ]]; then
    bash "$script_dir/verify-whitepaper-tag.sh" "$tag"
  fi
}

started=$(date +%s)
for attempt in {1..5}; do
  if verify_release "$started-$attempt"; then
    if [[ "$mode" == --assets-only ]]; then
      printf 'Verified public PDF, LaTeX ZIP and build record for %s at %s.\n' "$tag" "$GITHUB_SHA"
    else
      printf 'Verified public PDF, LaTeX ZIP, build record and tag %s at %s.\n' "$tag" "$GITHUB_SHA"
    fi
    exit 0
  fi
  if (( attempt < 5 )); then
    sleep 10
  fi
done
exit 1
