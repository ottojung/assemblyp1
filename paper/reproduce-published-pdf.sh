#!/usr/bin/env bash
# Rebuild a downloaded white paper from its standalone archive and build record.
set -euo pipefail

if (( $# != 1 )); then
  printf 'Usage: %s DOWNLOAD_DIRECTORY\n' "${0##*/}" >&2
  exit 2
fi
cd -- "$1" || exit 1
record=assemblyp1-white-paper.json
archive=assemblyp1-arxiv-source.zip
pdf=assemblyp1-white-paper.pdf

if ! fields=$(jq -ers '
  if length == 1 then .[0] else empty end
  | select(
      (.commit | type == "string" and test("^[a-f0-9]{40}\\z"))
      and (.edition | type == "string" and test("^(Development revision|paper-v[0-9]+\\.[0-9]+\\.[0-9]+)\\z"))
      and (.source_date_epoch | type == "number" and . >= 0 and . <= 9007199254740991 and floor == .)
      and (.pdftex_version | type == "string" and startswith("pdfTeX ") and (explode | all(. >= 32 and . != 127)))
      and (.source_zip_sha256 | type == "string" and test("^[a-f0-9]{64}\\z"))
      and (.sha256 | type == "string" and test("^[a-f0-9]{64}\\z"))
    )
  | [.commit, .edition, .source_date_epoch, .pdftex_version, .source_zip_sha256, .sha256]
  | map(tostring) | join("\t")
' "$record"); then
  printf 'Expected one complete white-paper build record in %s.\n' "$record" >&2
  exit 1
fi
IFS=$'\t' read -r commit edition epoch expected_pdftex zip_sha pdf_sha <<<"$fields"

printf '%s  %s\n' "$zip_sha" "$archive" | sha256sum --check
if [[ -e "$pdf" ]]; then
  printf '%s  %s\n' "$pdf_sha" "$pdf" | sha256sum --check
fi

source_dir=$(mktemp -d)
trap 'rm -rf -- "$source_dir"' EXIT
unzip -q "$archive" -d "$source_dir"
frozen_metadata="$source_dir/lean-proof-links.tex"
commit_url="https://github.com/ottojung/assemblyp1/commit/$commit"
if ! grep -Fqx "\newcommand{\AssemblyCommitURL}{$commit_url}" "$frozen_metadata"; then
  printf 'Build record commit %s differs from the frozen manuscript revision in %s.\n' "$commit" "$archive" >&2
  exit 1
fi
if ! grep -Fqx "\newcommand{\AssemblyPaperTag}{$edition}" "$frozen_metadata"; then
  printf 'Build record edition %s differs from the frozen manuscript edition in %s.\n' "$edition" "$archive" >&2
  exit 1
fi

actual_pdftex=$(pdflatex --version | sed -n '1p')
if [[ "$actual_pdftex" != "$expected_pdftex" ]]; then
  printf 'Expected %s\nFound %s\n' "$expected_pdftex" "$actual_pdftex" >&2
  exit 1
fi

(
  cd -- "$source_dir"
  SOURCE_DATE_EPOCH="$epoch" latexmk -norc -pdf -interaction=nonstopmode -halt-on-error main.tex
  printf '%s  main.pdf\n' "$pdf_sha" | sha256sum --check
)
printf 'Reproduced the published PDF from %s.\n' "$archive"
