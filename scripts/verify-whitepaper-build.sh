#!/usr/bin/env bash
# Check the relationship between the build record and the files about to be published.
set -euo pipefail
usage='usage: verify-whitepaper-build.sh DIRECTORY EDITION'
directory="${1:?$usage}"
edition="${2:?$usage}"
: "${GITHUB_SHA:?}"

pdf="$directory/main.pdf"
source_zip="$directory/assemblyp1-arxiv-source.zip"
build_record="$directory/assemblyp1-white-paper.json"
if [[ ! -s "$pdf" || $(head -c 5 "$pdf") != '%PDF-' ]]; then
  printf 'Expected a PDF at %s.\n' "$pdf" >&2
  exit 1
fi
if [[ ! -s "$source_zip" || ! -s "$build_record" ]]; then
  printf 'Expected a nonempty LaTeX archive and build record in %s.\n' "$directory" >&2
  exit 1
fi

pdf_checksum=$(sha256sum < "$pdf")
source_checksum=$(sha256sum < "$source_zip")
source_epoch=$(git show -s --format=%ct "$GITHUB_SHA")
jq -es --arg commit "$GITHUB_SHA" --arg edition "$edition" --argjson epoch "$source_epoch" \
  --arg pdf "${pdf_checksum%% *}" --arg source "${source_checksum%% *}" '
    if length != 1 or (.[0] | type) != "object" then
      error("expected one white-paper build record")
    else .[0]
    end
    | if .commit != $commit then error("build record commit differs from the build revision")
      elif .edition != $edition then error("build record edition differs from the release edition")
      elif .source_date_epoch != $epoch then error("build record source_date_epoch differs from the commit timestamp")
      elif (.pdftex_version
        | (type == "string" and startswith("pdfTeX ") and (explode | all(. >= 32 and . != 127))) | not)
        then error("build record pdftex_version must be a single pdfTeX version line")
      elif .sha256 != $pdf then error("build record sha256 differs from the PDF checksum")
      elif .source_zip_sha256 != $source then error("build record source_zip_sha256 differs from the archive checksum")
      else true
      end
  ' "$build_record" >/dev/null || exit 1
