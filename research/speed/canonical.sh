#!/usr/bin/env bash
set -euo pipefail
mkdir -p .lake/inputs
g++ -std=c++17 -O3 -Wall -Wextra research/speed/canonical.cpp -o .lake/inputs/canonical
.lake/inputs/canonical > .lake/inputs/canonical.txt.new
mv .lake/inputs/canonical.txt.new .lake/inputs/canonical.txt
