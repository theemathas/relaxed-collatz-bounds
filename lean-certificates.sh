#!/bin/sh
# Generate transient witnesses only. Lean validates every required property.
set -eu
inputs=.lake/inputs
mkdir -p "$inputs"
g++ -std=c++17 -O3 research/audit/search.cpp -o "$inputs/search"
"$inputs/search" | python3 -B research/audit/local.py > "$inputs/local.txt.new"
mv "$inputs/local.txt.new" "$inputs/local.txt"
