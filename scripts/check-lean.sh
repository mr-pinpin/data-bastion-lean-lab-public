#!/bin/sh
# CI and local entry point. The report may consume the output only on success.
set -eu
cd "$(dirname "$0")/.."
exec python3 scripts/check_lean.py
