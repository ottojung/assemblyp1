#!/usr/bin/env bash
# Run from the assembled Pages directory. Paper assets have a separate build record.
set -euo pipefail
# Mirror the upload action's treatment of symlinks and Git metadata.
find -L . \( -name .git -o -name .github \) -prune -o \
  -type f ! -path ./assemblyp1-white-paper.pdf \
  ! -path ./assemblyp1-arxiv-source.zip ! -path ./assemblyp1-white-paper.json \
  -printf '%P\0' |
  LC_ALL=C sort -z |
  xargs -0 -r sha256sum --
