#!/usr/bin/env sh
# PDF build for the AssemblyP1 white paper, with the source ZIP in publication mode.
#
# Uses a Guix manifest and a local profile (kept inside this directory
# and ignored by git, so no writable per-user Guix profile is required).
# Runs latexmk with pdflatex + biber.
set -eu

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here"

publication=
if [ "${1:-}" = --publication ]; then
  publication=1
  shift
fi

publication_dir=
if [ -n "$publication" ] || [ -n "${ASSEMBLYP1_PAPER_TAG:-}" ]; then
  publication_dir=$(mktemp -d "$here/.publication-build.XXXXXX")
  trap 'rm -rf -- "$publication_dir"' EXIT
  trap 'exit 1' HUP INT TERM
  # Use one revision for both the source ZIP and the PDF timestamp.
  revision=$(git rev-parse HEAD)
  python3 package-arxiv.py --stage "$publication_dir" --revision "$revision"
  SOURCE_DATE_EPOCH=$(git show -s --format=%ct "$revision")
  export SOURCE_DATE_EPOCH
else
  python3 generate-proof-links.py
fi

profile="$here/.guix-profile"
if [ ! -x "$profile/bin/latexmk" ]; then
  guix package -m manifest.scm -p "$profile"
fi

GUIX_PROFILE="$profile"
export GUIX_PROFILE
# The generated profile may reference unset variables; tolerate that.
set +u
# shellcheck disable=SC1091
. "$profile/etc/profile"
set -u

if [ -n "$publication_dir" ]; then
  # Compile from the same input set as the source ZIP, with no preview auxiliaries.
  (cd "$publication_dir" && latexmk -norc -pdf -interaction=nonstopmode -halt-on-error main.tex "$@")
  test -s "$publication_dir/main.pdf"
  mv -f "$publication_dir/lean-proof-links.tex" "$here/lean-proof-links.tex"
  mv -f "$publication_dir/assemblyp1-arxiv-source.zip" "$here/assemblyp1-arxiv-source.zip"
  mv -f "$publication_dir/main.pdf" "$here/main.pdf"
else
  exec latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex "$@"
fi
