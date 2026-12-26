#!/bin/sh
set -eu
cd "$(dirname "$0")"
test "$(git hash-object "$RELAXED_COLLATZ_UPSTREAM/windows.txt")" = 2ed42582c2e1d1ba53c78eae0d8fbb4917a21a37 || exit 1
g++ -O3 -std=c++17 emit.cpp -o emit
g++ -O3 -std=c++17 check.cpp -o check
./emit >hits
python3 -B verify.py
g++ -O3 -std=c++17 average.cpp -o average
./average
