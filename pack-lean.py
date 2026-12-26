"""Deduplicate per-residue witnesses for the D checker. No proof relies on this."""
import sys


def pack(lines):
    count = strips = references = 0
    for line in lines:
        depth, n = map(int, line.split())
        rows = {}
        intervals = []
        for _ in range(n):
            t, size = map(int, next(lines).split())
            indices = [str(t)]
            for _ in range(size):
                witness = next(lines).strip()
                indices.append(str(rows.setdefault(witness, len(rows))))
            intervals.append(" ".join(indices))
            references += size
        print(depth, ";".join(rows), ";".join(intervals), sep="|")
        count += 1
        strips += len(rows)
    if not count:
        raise ValueError("No leaves generated")
    print(f"{count} D leaves, {strips} witnesses, {references} uses", file=sys.stderr)


if __name__ == "__main__":
    pack(sys.stdin)
