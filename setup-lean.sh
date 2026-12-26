#!/bin/sh
# Run from the repository root with an already-built upstream Lean project.
set -eu
: "${RELAXED_COLLATZ_UPSTREAM:?Set this to the pinned external checkout}"
upstream=$(cd "$RELAXED_COLLATZ_UPSTREAM" && pwd -P)
pin=c647b37ea852839c70535d32f80eba1755bf1cbe
test "$(git -C "$upstream" rev-parse HEAD)" = "$pin" ||
    { echo "Expected upstream revision $pin" >&2; exit 1; }
git -C "$upstream" diff --quiet HEAD -- lean windows.txt ||
    { echo "Upstream has modified inputs" >&2; exit 1; }
test -f "$upstream/lean/.lake/build/lib/lean/RelaxedCollatz.olean" ||
    { echo "Build upstream first" >&2; exit 1; }

link_dir() {
    if test -L "$2" && test "$(readlink -f "$2")" = "$(readlink -f "$1")"; then
        return
    fi
    test ! -e "$2" && test ! -L "$2" ||
        { echo "Refusing to overwrite $2" >&2; exit 1; }
    ln -s "$1" "$2"
}
link_dir "$upstream" .upstream
mkdir -p .lake/packages
for pkg in "$upstream"/lean/.lake/packages/*; do
    test -d "$pkg" || continue
    link_dir "$pkg" ".lake/packages/$(basename "$pkg")"
done
