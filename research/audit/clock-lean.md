# The geometric clock and bounded terminal costs in Lean

All times count U and D separately. Logarithms in the time bounds are natural.
The statements below describe the clock and endgame of the ordinary resampling
argument. See [OrdinaryMoments.lean](../../Bounds/OrdinaryMoments.lean) for
the integration of its parts. The Lean namespace is `Bounds.Resample`.

## The independent clock

The measure assigned to a halving count $s$ at odd-up count $d$ is
$2^{-s}$ times the cardinality of `Bounds.Tao.words s d`. It is the law
of a sum of $d$ independent positive geometric variables of mean two.
The formal proof works with these masses directly.

[ClockTail.lean](../../Bounds/ClockTail.lean) proves that the sum over
$s<3d$, $|s-2d|\le\varepsilon d$ is at most one (`clock_upper`), and for
each $\varepsilon>0$ and natural $A$ is eventually at least $1-d^{-A}$
(`clock_tail`). For $F(s,d)$ the cumulative mass through $s$, the word
recursion gives
$$
F(s+1,d+1)=\tfrac12(F(s,d+1)+F(s,d)),
\qquad F(s,0)=1,\quad F(0,d+1)=0.
$$
Induction using $\cosh t\le e^{t^2/2}$ bounds $F(s,d)$ and $1-F(s,d)$
by $\exp(\pm t(s-2d)+st^2/2)$ respectively for $t\ge0$. A small fixed
$t$ gives exponential decay of both tails. This argument makes no
independence assumption about ordinary trajectories at large times.

## Transfer to every input

The interface `OddTail C` in [Orbit.lean](../../Bounds/Orbit.lean) is
an **input** to the endgame. For each natural $A$, uniform in $z,N$,
the proportion among the first $N$ positive odd integers failing to
visit $[1,2^z]$ between times $\log N/10$ and $C\log N$ is at most
$K_A/(z+1)^A$. The proof of this input needs the arithmetic resampling
argument in addition to the independent clock.

For $C>3/\log(4/3)$ the theorem `ordinary_tail` gives the same form of
failure bound on $1\le x\le N$ with times **relative to each input**
$$
\log x/20\le t\le C\log x.
$$
On a dyadic block of odd indices the top half has $N\le x<2N$ where
$x$ denotes the odd integer, so the odd-input bound works there. Sum
the halves geometrically. For even $x$ use one initial halving and
$C\log 2\ge1$. The least successful $z$ is `level C x`.
[OrbitMoment.lean](../../Bounds/OrbitMoment.lean) proves every natural
moment of this level is bounded uniformly over initial intervals.
For the $p$-th moment, use the tail at $A=p+2$ and sum the finite
layers against $(z+1)^p$. The remaining reciprocal squares telescope
against $2/(z+1)-2/(z+2)$.

## Relaxed suffix and exceptions

[OrbitFinish.lean](../../Bounds/OrbitFinish.lean) defines `suffix C x`
as the minimum relaxed suffix length after an ordinary prefix in this
clock window. The witness in `suffix_spec` counts both pieces exactly.
The minimum exception count over **all** paths to 1 is `exceptions x`,
characterized by `exceptions_iff`. For every $x>0$,
$$
\operatorname{exceptions}(x)\le\operatorname{suffix}(C,x),
\qquad \tau(x)\le C\log x+\operatorname{suffix}(C,x).
$$
The uniform quadratic theorem bounds the suffix by an absolute constant
times the square of `level C x`. Thus `suffix_moments` and
`exception_moments` give, for either function $f$ and every natural $p$,
$\sum_{x=1}^N f(x)^p\le B_p N$ for all $N$. The same ordinary clock
works simultaneously for every moment. These bounds allow exceptions
and do not prove that the ordinary orbit reaches 1.

The clock, ordinary transfer and level moment lemmas use only
`propext`, `Classical.choice` and `Quot.sound`. The suffix and exception
theorems additionally inherit `Lean.ofReduceBool` and
`Lean.trustCompiler` through verified reachability results. The
endgame does not add a native checker. No new axioms or admissions
are used. Build with `lake build Bounds.ClockTail Bounds.OrbitFinish`
after following the repository's Lean setup instructions.

## Stronger tail input

[OrbitLevel.lean](../../Bounds/OrbitLevel.lean) and
[OrbitPower.lean](../../Bounds/OrbitPower.lean) accept `OddPower C`
in place of `OddTail C`. This strengthens the failure estimate to
$K\exp(-cz)$ for some $c,K>0$. The dyadic transfer is unchanged.
Summing layers against $\exp(cz/2)$ now gives a bounded exponential
moment of `level C x`. For $R=\operatorname{suffix}(C,x)$ put
$L=\operatorname{level}(C,x)+2$. Apply `steps_log_saving` to the
endpoint of a successful prefix, obtaining
$(1+\lfloor\log_2 L\rfloor)R\le K' L^2$. Hence
$\log(2+R)\ll1+\lfloor\log_2 L\rfloor$, giving the stronger result
$$
\sup_{N\ge1} \frac1N\sum_{x=1}^N
  \exp\!\left(c'\sqrt{R\log(2+R)}\right)<\infty
$$
for some $c'>0$. This holds as well with $R$ the minimum exception
count. The relevant transfer declarations are `ordinary_power`,
`level_power`, `suffix_power` and `exception_power`. The first two
use only the three standard axioms, the last two inherit the same
native dependencies as their polynomial versions.
