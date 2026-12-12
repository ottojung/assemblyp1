#!/usr/bin/env bash
# Run from the assembled Pages directory. Paper assets have a separate build record.
set -euo pipefail
sha256sum index.html programmers/index.html biologists/index.html
find programmers/assets biologists/assets -type f -print0 |
  LC_ALL=C sort -z |
  xargs -0 -r sha256sum
