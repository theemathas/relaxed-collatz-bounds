#!/usr/bin/env bash
# Generate transient witnesses only. Lean validates every required property.
set -euo pipefail
inputs=.lake/inputs
mkdir -p "$inputs"
g++ -std=c++17 -O3 research/audit/search.cpp -o "$inputs/search"
"$inputs/search" | python3 -B research/audit/local.py > "$inputs/local.txt.new"
mv "$inputs/local.txt.new" "$inputs/local.txt"
python3 -B research/audit/chains.py | python3 -B pack-lean.py > "$inputs/rectangles.txt.new"
mv "$inputs/rectangles.txt.new" "$inputs/rectangles.txt"
python3 -B pack-reverse.py > "$inputs/ternary.txt.new"
mv "$inputs/ternary.txt.new" "$inputs/ternary.txt"

bash research/speed/canonical.sh
