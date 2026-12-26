# Simultaneous variable exception caps in Lean

Write $c_0=3/\ln(4/3)$, $L=\ln N$. For positive integer $x$ define
$\tau_F(x)$ by allowing at most $F$ applications of $U$ at even inputs,
with value infinity if no such path exists. Cost counts every single
upward operation and every single halving.

[Bounds.Cap.bounds](../../Bounds/LadderCap.lean) proves the following
simultaneous two-sided estimate. There are absolute $c,C,K>0$ such
that for all $N$ and real $E\ge1$, outside at most
$NK\exp(-c\sqrt E)$ inputs $0\le x<N$, every real $E\le F\le L$
satisfies

$$
 c\sqrt{F\ln x}\le c_0\ln x-\tau_F(x)\le C\sqrt{F\ln x}.
$$

Here and below statements involving $\ln x$ for the original problem
are for positive $x$. The upper estimate on $\tau_F$ includes existence
of an admissible path. This gives the square-root order for caps
diverging arbitrarily slowly. The constants in the proof favor simple
inequalities. Determining the leading constant is a separate problem.

## How the two cap ranges fit together

The lower estimate on time comes from
[Bounds.Variable.simultaneous](../../Bounds/VariableLower.lean),
which bounds all paths at once. The rest of this note concerns
the time upper estimate.

For one fixed $E\le L$, [Bounds.Cap.upper](../../Bounds/LadderCapUpper.lean)
gives a saving at least $c\sqrt{E L}$, with the same form of exceptional
count. At $1+\ln L\le c\sqrt E$ the proof uses the direct simultaneous
test described below. The complementary range needs a more careful
accounting of the ordinary phase.

Use the same one-exception block idea on a smaller constant fraction
of the input bits. For the low word $x<2^b$ retain the front path's
up count bound and halving count $b$, removing any unnecessary
trailing ups. The [lift](../../Bounds/LadderCapLift.lean) is exact,
preserves the exception bound, and simultaneously takes
$x+2^b t$ to $3^i t+j$ for all $t\ge0$, where $j\le2\cdot3^i$.
This gives a whole progression to which the
[ordinary clock estimate](../../Bounds/ProgressOrdinary.lean)
applies. Average its exceptional count over the low words using
[rectangles](../../Bounds/LadderCapCount.lean). This avoids a union
over the possible $i,j$. A terminal threshold with bit length a
small constant times $\sqrt E$ permits paying both the time and
exceptions for the relaxed suffix from the quadratic theorem.
The progression estimate loses a term $O(1/L)$ in failure probability.
The assumption $c\sqrt E\le1+\ln L$ puts this within
$O(\exp(-c\sqrt E))$.

Finally use a [grid](../../Bounds/LadderCap.lean) of caps
$(\sqrt E+j)^2$ for integers $j\ge0$. The probabilities sum as a
geometric tail. A cap between grid points is at most four times
the preceding grid point, so monotonicity gives the desired order.

## Earlier direct test for larger caps

[Bounds.Variable.upper](../../Bounds/LadderVariable.lean) proves that
there is $c>0$ such that for all $2\le E\le L$ with
$2(1+\ln L)\le c\sqrt E$, outside at most
$8N e^{-100c\sqrt E}$ integers $0\le x<N$, simultaneously for every
real $F\in[E,L]$,

$$
 \tau_F(x)\le c_0\ln x - \frac{\sqrt{F\ln x}}{200000000}.
$$

This earlier bound requires $E\ge C'(1+\ln\ln N)^2$.

Use $u=\lceil E/100000\rceil$ blocks with $340m^2$ halvings each,
$m=\lfloor\sqrt{L/E}\rfloor$. A one-exception policy gives a common
negative exponential tilt for its normalized up-count deviation, by
the [single-block result](../speed/single.md) and a uniform moment
estimate. Repeating the blocks gives a path with $b=340m^2u$ halvings
and up count $a\le b/2-mu/8$ except for an exponentially small fraction
in $u$. See [front](../../Bounds/LadderVariableFront.lean).

Truncate the path at minimum slope. This retains at most $u$
exceptions and a physical-time saving at least $mu/8-O(1)$ after
including $c_0$ times the logarithm of the endpoint as future cost.
Ordinary blocks from state $y$ now have $\lfloor\ln(y)/2\rfloor$
halvings before truncation. A block whose number of ups exceeds
half its length in halvings by at most $\sqrt{M b'}$, with $b'$ its
halving count, pays for itself by a drop in
$c_0\ln y+10^5\sqrt{M\ln y}$, down to $\ln y\le30000M$.

The [simultaneous test](../../Bounds/LadderVariableJourney.lean) over
all eligible reachable states costs $O(N(L+1)^4e^{-M/2})$. This
avoids assuming that later states are uniformly distributed. Take
$M=1000c\sqrt E$ with $c$ sufficiently small and let the uniform
quadratic result pay $O(M^2)$ for both terminal time and terminal
exceptions. The [allocation](../../Bounds/LadderVariableAllocate.lean)
keeps both the exception count and the time within budget. The
polynomial cost of the simultaneous test explains the lower restriction
on $E$. Finally take a union over all integer caps between
$\lfloor E\rfloor$ and $\lfloor L\rfloor$, absorbing that factor into
the exponential bound and using monotonicity for intermediate caps.

## Trust and replay

The upper estimate uses the upstream native certificate through
quadratic descent. Its axiom list adds Lean.ofReduceBool and
Lean.trustCompiler to the standard three. For the latest simultaneous
result run `lake --no-cache build Bounds.LadderCap`.
