#!/usr/bin/env bash
# Replays the Lean proofs. Needs elan (or Lean 4.19.0 on PATH) and network access for the Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")"
lake update
lake exe cache get
for f in Fooling.lean Dimension.lean QuaternionEncoding.lean; do
  echo "## $f sha256 $(sha256sum "$f" | cut -d' ' -f1)"
  lake env lean "$f"
  echo "exit $?"
done
