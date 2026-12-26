#!/usr/bin/env bash
# Run from the repository root after lake --no-cache build.
set -euo pipefail
export LC_ALL=C

output=$(lake env lean AuditAll.lean) || {
    printf '%s\n' "$output" >&2
    exit 1
}
printf '%s\n' "$output"
expected=$(find Bounds -type f -name '*.lean' -print | sed 's/\.lean$//;s,/,.,g')
diff -u <(printf '%s\n' Bounds "$expected" | sort) \
        <(printf '%s\n' "$output" | sed -n 's/^audit-module //p' | sort)
echo "Every project source module was included."
