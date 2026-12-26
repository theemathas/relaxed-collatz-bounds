# Ordinary Collatz, small terminal states and relaxed suffixes

Checked with Lean 4.28.0. This guide describes the link between the
[paired Fourier proof](../recurrence/tao-lean.md) and the
[clock and moment guide](clock-lean.md). For the history of the
resampling approach, related work and comparisons see
[resampling](resampling.md), [timed](timed.md) and
[literature](../literature.md). The argument uses ideas from
[Tao's paper](https://arxiv.org/abs/1909.03562) on ordinary Collatz.
All the ingredients used for the ordinary visit bound are proved here
in Lean. The proof does not import a Fourier decay or mixing theorem.

## Statements

Write $B=3/\ln(4/3)$. A single ordinary operation is $D$ at even
inputs or $U$ at odd inputs. For every $C>B$ there are $c,K>0$
such that for **all** integers $z,N\ge0$ at most $KNe^{-cz}$
integers $1\le x\le N$ have no visit to $[1,2^z]$ in the time window
$$
                   (\ln x)/20\le t\le C\ln x.
$$
Thus every diverging target is reached in natural density one.
The integer $z$ can grow arbitrarily slowly with $N$. This statement
does not say that almost all inputs reach 1.

For a relaxed consequence, let $R_C(x)$ be the least length of a
relaxed suffix to 1 after any such ordinary prefix, with no condition
on the state at the join. Let $E(x)$ be the minimum number of uses of
$U$ on even states for any trajectory to 1. For either $V=R_C$ or
$V=E$, one has for some $a,A>0$ and every $N$
$$
       \sum_{x=1}^N \exp\left(a\sqrt{V(x)\ln(2+V(x))}\right)\le AN.
$$
In particular the ordinary prefix and short exceptional suffix are
available on the same trajectory.

See [OrdinaryMoments](../../Bounds/OrdinaryMoments.lean),
[OrdinaryPower](../../Bounds/OrdinaryPower.lean) and
[OrbitFinish](../../Bounds/OrbitFinish.lean). The ordinary visit and
level results require just propositional extensionality, choice and
quotient soundness. The relaxed conclusions use the uniform path
estimates and their native certificate dependencies.

## Complete odd blocks

Use the $N$ odd starting points $2x+1$, $0\le x<N$. Write
$p(N,z)$ for the failure fraction using the window
$[\ln N/10,C\ln N]$ at this scale. Fix $d=\lfloor(\log_2 N)/1000\rfloor$,
$m=9d$. First observe after exactly $r=d+m$ odd operations at an odd
endpoint $y$. When this requires $b$ halvings, the elapsed time is
$b+r$. For the word $w$ of up positions and its offset numerator
$v(w)$ the identity is
$$
             2^b y=3^r(2x+1)+v(w).
$$
The right $y$ residue is $v(w)/2^b$ modulo $3^r$. Use the complete
blocks of length $2\cdot3^r$ numbered $j+1$ for
$0\le j< J_b=\max(0,\lfloor N/2^b\rfloor-1)$, starting at zero for
block zero. Each block has exactly one odd representative in the
required residue. The omitted first block ensures positivity since
$v(w)<2^b3^r$, and the upper endpoint gives $x<N$. The identity
forces the prescribed parity history, by peeling one halving at a
time from the end. Distinct labels give distinct $x$, since the
ordinary trajectory is unique and leaving an odd endpoint forces
another up. See [LiftWord](../../Bounds/LiftWord.lean),
[LiftSite](../../Bounds/LiftSite.lean) and
[LiftMass](../../Bounds/LiftMass.lean).

## Transfer with the clock

At fixed $b$ use the test $g$ of the endpoint residue given by
$2^b/N$ times the number of its representatives with a successful
continuation in the remaining clock. This lies in $[0,1]$.
Apply [the joint estimate](../recurrence/tao-lean.md) and sum over
$b<30d$. Keep only terms splitting $b=s+t$ with
$s<3d,\ |s-2d|\le\varepsilon d$ and $t<3m,\ |t-2m|\le m$.
The $s$-weight is the independent geometric clock mass at $d$ ups.
For each $s$, the inner sum counts representatives in
$3^d J_{s+t}$ blocks for the $m$-up word with $t$ halvings, and
normalizes them by $3^d N/2^s$. These are valid for
$N_s=\lfloor 3^d N/2^s\rfloor$ comparison inputs. Any witness from
their window must occur after the comparison word, since
$t+m\le(\ln N_s)/10$. Shifting the time by $d+s$ puts such a
witness inside the original window if $\varepsilon$ is sufficiently
small in terms of $C-B$. This is precisely
[the scale argument](../../Bounds/EntropyResampleScale.lean).

Thus for each $s$ the lost normalized mass is at most $p(N_s,z)$.
The total available before losses is at least $1-O_A(d^{-A})$
by geometric clock concentration and $2^b J_b/N\ge1-2^{b+1}/N$.
The discarded $s$-weight is also $O_A(d^{-A})$.
Take one extra exponent of precision for the sum of Fourier errors.
[The resulting one-step law](../../Bounds/LiftLaw.lean) gives some
admissible $s$ with
$$
              p(N,z)\le p(N_s,z)+K_A d^{-A}.
$$
This applies uniformly in $z$. It involves no claim that an endpoint
of the actual orbit is uniformly distributed.

## Stop where the elementary method is effective

The [first version](../../Bounds/EntropyResample.lean) telescopes
the errors to obtain all inverse powers in $z$. To obtain exponential
decay instead, write $h=\lfloor z/10000\rfloor$ and suppose $h$
is large. Nonzero failure implies $N\ge2^{1000h}$ since a short
prefix grows by at most four per step. When $d\le e^{ch}$ apply
ordinary drift at a fixed $B<D<C$. The binary test takes $h$
halvings per block and marks a bad block if its up count exceeds
$(1+\delta)h/2$ for a small fixed $\delta>0$. See
[DensityPolicy](../../Bounds/DensityPolicy.lean).
The record argument gives a visit below $2^{h+1}$ by $D\ln(2N)$
unless a bad block is encountered, and the visit cannot be too early
for $x\ge N/2^h$. Counting all possible preceding counts and small
starting points gives
$$
 p(N,z)\le 2^{1-h}
       +8(D\ln(2N)+1)^3 e^{-\delta^2 h/2}\le 10e^{-ch}
$$
for suitably small $c$. The first bound uses that the total clock
is at most $2^h$ at these scales. See
[PowerShort](../../Bounds/PowerShort.lean) and
[PowerTerminal](../../Bounds/PowerTerminal.lean).

For $d>e^{ch}$ apply the transfer with $A=2$. Since $d$ falls
strictly, the potential $2K_2/\max(e^{ch},d+1)$ increases by at
least the error $K_2/d^2$ at each step. It is bounded by
$2K_2 e^{-ch}$. This proves the uniform bound
[Resample.power](../../Bounds/PowerLaw.lean). The transfer to all
integers uses dyadic summation and stripping initial powers of two.
The stretched exponential conclusion uses the extra logarithm in
the [uniform relaxed estimate](../recurrence/lean-ladder.md).
