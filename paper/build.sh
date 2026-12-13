#!/usr/bin/env sh
# PDF build for the AssemblyP1 white paper.
#
# Uses a Guix manifest and a local profile (kept inside this directory
# and ignored by git, so no writable per-user Guix profile is required).
# Runs latexmk with pdflatex + biber.
set -eu

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here"

tagged_build=
if [ -n "${ASSEMBLYP1_PAPER_TAG:-}" ]; then
  tagged_build=$(mktemp -d "$here/.tagged-build.XXXXXX")
  trap 'rm -rf -- "$tagged_build"' EXIT
  trap 'exit 1' HUP INT TERM
  python3 package-arxiv.py --stage "$tagged_build"
  # Match the published build record, even when a local shell sets another epoch.
  SOURCE_DATE_EPOCH=$(git show -s --format=%ct HEAD)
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

if [ -n "$tagged_build" ]; then
  # Compile from the same input set as the source ZIP, with no preview auxiliaries.
  (cd "$tagged_build" && latexmk -norc -pdf -interaction=nonstopmode -halt-on-error main.tex "$@")
  test -s "$tagged_build/main.pdf"
  mv -f "$tagged_build/lean-proof-links.tex" "$here/lean-proof-links.tex"
  mv -f "$tagged_build/main.pdf" "$here/main.pdf"
else
  exec latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex "$@"
fi
