# Coalescence at equal up counts

Use the ordinary shortcut map, one halving per step,
$$
 T(x)=\begin{cases} x/2& (x\text{ even}),\\
                     (3x+1)/2& (x\text{ odd}).
      \end{cases}
$$
Write a shortcut by the bit 0 or 1 according to its up count.

**Lemma.** For every integer $d\ge1$ there is a residue class
$x\bmod 2^b$, with $b\le 3+2\lceil\log_{4/3}d\rceil$, on which
$x$ and $x+d$ coalesce after $b$ shortcuts with equal total up counts.
In particular this has positive probability on unbiased bits, uniformly
positive for $d$ in any fixed finite range.

**Proof.** In each row use the two words shown, from left to right.
The congruence is on the smaller input $x$. The new difference is the
output from the larger input minus that from the smaller one.

| Current $d$ | Condition on $x$ | At $x$ | At $x+d$ | New difference |
| --- | --- | --- | --- | --- |
| even | $0\pmod 2$ | 0 | 0 | $d/2$ |
| $1\pmod 4$, $d>1$ | $1\pmod 4$ | 10 | 01 | $(3d+1)/4$ |
| $3\pmod 4$ | $2\pmod 4$ | 01 | 10 | $(3d-1)/4$ |
| $1$ | $4\pmod 8$ | 001 | 100 | $0$ |

These are direct substitutions. In the last row both outputs are
$(3x+4)/8$. Before the last row the new difference $d'$ is positive
and satisfies $d'-1\le (3/4)(d-1)$. Thus at most
$\lceil\log_{4/3}d\rceil$ of the reducing rows are needed.

A row of length $j$ with up count $a$ uses just $j$ fresh bits.
Adding $2^j t$ to both inputs adds $3^a t$ to both outputs.
The common multiplier is odd, so the next required class on the
smaller output can always be imposed by extending the input class.
This gives the claimed single residue class on the original input.
The same argument works conditionally whenever the two starting states
have equal odd multipliers on the unexposed input and fixed displacement.
