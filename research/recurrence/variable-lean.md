# Simultaneous variable exception caps in Lean

Write $c_0=3/\ln(4/3)$, $L=\ln N$. For positive integer $x$ define
$\tau_F(x)$ by allowing at most $F$ applications of $U$ at even inputs,
with value infinity if no such path exists. Cost counts every single
upward operation and every single halving.

[Bounds.Variable.upper](../../Bounds/LadderVariable.lean) proves that
there is $c>0$ such that for all $2\le E\le L$ with
$2(1+\ln L)\le c\sqrt E$, outside at most
$8N e^{-100c\sqrt E}$ integers $0\le x<N$, simultaneously for every
real $F\in[E,L]$,

$$
 \tau_F(x)\le c_0\ln x - \frac{\sqrt{F\ln x}}{200000000}.
$$

Combining [Bounds.Variable.simultaneous](../../Bounds/VariableLower.lean)
at $u=E$ gives the matching lower bound
$\tau_F(x)\ge c_0\ln x-C\sqrt{F\ln x}$ for some absolute $C$,
outside an additional $100000Ne^{-E}$ inputs. These constants were
chosen for proof convenience. The Lean upper bound here requires
$E\ge C'(1+\ln\ln N)^2$. The earlier
[analytic proof](variable-upper.md) targets arbitrary divergent caps.

The proof of the upper estimate uses the standard three axioms plus
the upstream certificate through the terminal quadratic bound, visible
as Lean.ofReduceBool and Lean.trustCompiler in the audit.

## Argument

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
