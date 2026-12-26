# A positive exception threshold for paths to a typical target

Use [the reverse speed theorem](speed.md), with its assumptions.
Here we study the number of exceptions in the **original forward
direction**. All the statements here are outside Lean.

For a fixed positive source $w$, sample a unit $x$ (an integer
prime to three) up to $N$, in natural counting measure. Let
$L=\log_2 x$, $\alpha=\log_2 3$, and $d_\rho(w,x)$ the shortest
length under the hard budget $\lfloor\rho L\rfloor$ of ups at even
inputs, with value infinity on failure.

**Theorem.** There is a computable critical rate
$$
                           \rho_*>23/100.                       \tag{1}
$$
For $\rho<\rho_*$ and any fixed $C$, at most $O(N^{1-c})$ targets
admit such a path of length $\le CL$, with $c>0$ depending on the
parameters. For $\rho>\rho_*$, in probability,
$$
       \frac{d_\rho(w,x)}{L}\to
               \frac1\alpha+(1+1/\alpha) f_R(\rho) .           \tag{2}
$$
The decreasing (in the weak sense), convex function $f_R$ defined
below is computable in the interior at rational arguments.
At any fixed positive tolerance, the exceptional target counts are
$O(N^{1-c})$ for the lower estimate and
$O(N\exp(-c'\sqrt{\ln N}))$ for the upper estimate.
The constants are independent of the choice of fixed source in
(1)–(2), though the error bounds can depend on it. We leave the
critical hard budget open. Below it the [long-excursion argument](power.md)
strengthens the time cutoff to a small positive power of the target.
There is no exclusion with unrestricted time.

## 1. Policies and run counts

Use reverse words made of doublings and inverse ups, preserving units.
Their counts $a,b$ of inverse ups and doublings give gain $r=\alpha a-b$.
For each such word group inverse ups into the $b+1$ runs separated by
the doublings, allowing empty runs. Set
$$
                 e=\sum_{\text{runs}}\lfloor l/2\rfloor
$$
where $l$ denotes run length. Inverse ups switch parity. An exception
occurs when the reverse input of an inverse up is odd. Every run
following a doubling starts even, so the actual exception count lies
between $e$ and $e+1$, with the upper correction needed only for
an initial odd-length run from an odd input. The surrogate $e$
is monotone under extension and superadditive across cuts, with at
most one extra charge at each join. In particular it depends on the
word alone. This avoids mixing real parity tests into a ternary model.

A policy, from an unbiased ternary residue with **first trit 1**,
takes a fixed number $a\ge1$ of inverse ups, using just $a+1$ trits
and stopping at the last inverse up. For the pairs below charge two
extra doublings for a reset **before** the policy. In fact one or
two suffice to make the first trit 1 and the state even, regardless
of the current unit. Put
$$
   B=2+\mathbb E b,\qquad E=\mathbb E e,\qquad G=\alpha a-B.
$$
Retain policies with $G>0$, and let $\mathcal K_R$ be the closed
upward convex hull of $(u,z)=(B/G,E/G)$. The greedy construction
of [Section 1 of the speed proof](speed.md#1-the-residue-model) at
large $a$ shows this set is nonempty. Set
$$
 \rho_*=\inf z,\quad f_R(\rho)=\inf_{z\le\rho} u,\quad
 V_R(\gamma)=\inf (u+\gamma z)\quad(\gamma\ge0),                \tag{3}
$$
with infima over this set. In its interior domain
$\rho>\rho_*$, separation as in [the forward proof](../speed/tradeoff.md)
gives $f_R(\rho)=\sup_{\gamma\ge0}(V_R(\gamma)-\gamma\rho)$.
Below $\rho_*$ that supremum is infinite by $V_R(\gamma)\ge\gamma\rho_*$.

The reset rule realizes a sequence of copies of any of these
policies. Each reset is chosen from the known first trit. Subsequent
trits remain unbiased and the policy costs, **with two charged for
every reset**, are independent, by the fresh-trit rule in the speed
proof. Total actual doubling cost is at most the charge, actual gain
at least the charge-based gain and the actual exception count
exactly the sum of the $e$'s. This works also for finite concatenations
of different policies. Repetitions with weights proportional to the
respective total mean gains approximate every convex combination.

## 2. An entropy obstruction

For $s>0$ and $0<y<1$ with $ys^2<1$, put
$W=(1+s)/(1-ys^2)$. We have for every policy
$$
                    (\ln W) B+\ln(1/y)E\ \ge\ a\ln(3s).        \tag{4}
$$
Indeed the generating function for all words with $b$ doublings,
assigning weight $s$ to an inverse up and $y$ to each surrogate
exception, is $W^{b+1}$ by the run formula. For any fixed word
with $a'$ inverse ups, an initial unit with prescribed first trit
satisfies the required divisibility with probability at most
$3^{1-a'}$. The whole word determines one residue modulo $3^{a'}$.

Repeat the policy $j$ times including the actual resets. For
$\lambda>\ln W$, sum the weights $\exp(-\lambda b')y^{e'}$ of
all legal words with $a'=ja$ inverse ups. The expected sum is
at most
$$
                  \frac{3W}{1-We^{-\lambda}}(3s)^{-ja}.
$$
The selected word alone contributes in expectation at least
$\exp(-\lambda jB)y^{jE}$ by Jensen's inequality. Let $j\to\infty$
then $\lambda\downarrow\ln W$, proving (4).

Take $s=9/5,\ y=1/100$, so $W=7000/2419$. Put
$D=\ln(27/5)/\alpha$, $\gamma_0=\ln100$. For retained policies equation (4) becomes
$$
           \gamma_0 z\ \ge\ D+(D-\ln W)u,\qquad
                D>\max(\ln W,0.23\gamma_0).                   \tag{5}
$$
The strict comparisons follow without rounding from these integer
power checks, reproducible in Python.

~~~python
from fractions import Fraction as F
assert 2**317 > 3**200
assert F(27, 5)**200 > F(7000, 2419)**317
assert F(27, 5)**20000 > 100**(23*317)
~~~

The infimum defining $\rho_*$ is unchanged when taken just over
retained policies, proving (1). Choose one such policy with rate
$Z$. By (5), policies with $z\le Z+1$ have
$$
             u\le U=(\gamma_0(Z+1)-D)/(D-\ln W).
$$
Use this on a minimizing sequence of policies and take a convergent
subsequence to obtain $(u,\rho_*)\in\mathcal K_R$ with $u\le U$.
It matters here to apply (5) **before** upward closure in $u$.
Consequently for $\gamma>0$
$$
        (V_R(\gamma)-U)/\gamma\le\rho_*\le V_R(\gamma)/\gamma.
$$
The lower bound uses the displayed minimizer, and the upper bound
uses $u\ge0$ for every pair. The two bounds converge together.

## 3. Exponential lower deviations with a penalty

Here are details verifying that the slope in (3) is the true optimum,
in spite of noncausal word choices and the resets. For fixed
$\gamma\ge0$ and $0<v_0<V_R(\gamma)$ we claim on unbiased input
with either first unit trit that
$$
 \Pr(\text{some gain }\ge H\text{ with }b+\gamma e\le v_0H)
                              \ll e^{-cH}.                     \tag{6}
$$

First write $B_a^t$ for the minimum of $b+t e$ through $a$ inverse
ups for $t\ge0$. It is nondecreasing in $a$, depends on only the
first $a+1$ trits, and is at most $(3+t)a$ by the greedy policy.
For $M_a^t=\max_{i=1,2}\mathbb E_i B_a^t$ the sequence $M_a^t+2$
is subadditive. One may reset after the first piece, avoiding
the possible extra run charge. The two means differ by at most one
by prepending a doubling. Thus $B_a^t/a$ converges in mean and
probability to $\mu_t=\inf_a(M_a^t+2)/a$ by the iid reset argument
of Section 1 of the speed proof. In detail, a fixed near-optimal block
with two doublings charged per reset gives exponential upper tails
at every fixed tolerance. Convergence of both expectations and the
uniform bound imply the lower tails tend to zero too. Hence (1) of
that proof holds for $B_a^t,\mu_t$.

Take $v_0<v<v'<V_R(\gamma)$ and set
$$
            t=\gamma/(1+v'),\qquad p=\alpha v'/(1+v').
$$
Then $p<\mu_t$. In fact for a minimizing policy with first trit 1,
$$
       (1+v')(B+tE-pa)= B+\gamma E-v'G .
$$
When $B/a\ge(p+\alpha)/2$ the left side divided by $a$ is uniformly
positive. Otherwise $G/a\ge(\alpha-p)/2$, and the right side is at
least $(V_R(\gamma)-v')G$. This proves the strict claim since
$B+tE=\mathbb E_1 B_a^t+2$.

Now apply [Section 3 of the speed proof](speed.md#3-exponential-lower-deviations)
with the following changes. Mark a block as cheap when its **local**
$b+\gamma e$ is at most $vh$. Total charges of disjoint blocks
are bounded by the original charge, and the plain doubling cutoff
still holds. Take $\eta$ sufficiently small in terms of $v,v',\gamma$.
All estimates on offsets, cuts, trit precision and numbers of tests
are unchanged. On restarting the charge of the new path is at most
$$
      vh+\lfloor\eta h\rfloor+C_1+\gamma(A+1),
$$
since it introduces a word with $A$ inverse ups before a subword
of the original block. Here
$A=(B-\log_2 R)/\alpha\le\eta h/\alpha+O(1)$ for the restart counts
$A,B$ and bounded ratio range $J$ in that proof. Its gain is at
least $(1-\eta)h-\alpha$. Thus for small enough $\eta$ the restarted
counts satisfy
$$
 b'+\gamma e'\le v'(\alpha a'-b'),\qquad b'+t e'\le p a'.
$$
The uniform-in-horizon estimate above supplies the required $o(1)$
probability. The same Markov argument and summation over rounded
lists prove (6).

For computability use the sum in [Section 5 of that proof](speed.md#5-two-sided-approximation),
splitting $P_{a,b}$ further by the surrogate exception count $e$
and using weight $\exp(t(qh-b-\gamma e))$ for rational $t>0$.
There are at most $1+a$ possible exception counts. The additional
polynomial factor causes no problem in the tail, and comparisons
of the gain bounds are integer power comparisons. The product upper
bound still holds by superadditivity. The forward implication from
$q<V_R(\gamma)$ to a sum strictly below one follows by (6) exactly
as there. Conversely if $q>V_R(\gamma)$, choose a policy whose mean
charge per mean gain is below $q$. A fixed number of copies asymptotic
to $(1+\delta)mh/G$ for small $\delta>0$ reaches gain $mh$ within
charge $qmh$ with probability tending to one, by bounded iid
concentration. This contradicts a sum below one. The tests and
policy enumeration therefore compute $V_R(\gamma)$ for rational
$\gamma\ge0$. Equation (5) and the bounds following it give two-sided
approximation of $\rho_*$ using policies for the upper bounds.
For $f_R$ in the interior use (3) at rational penalties for lower
bounds and finite mixtures with strict budget slack for upper
bounds. Continuity of $V_R$ at positive penalties follows from
concavity and finiteness, and right continuity at zero from testing
fixed policies.

## 4. Physical paths

The argument of [Section 4 of the speed proof](speed.md#4-transfer-to-physical-paths)
gives the following stronger form of the lower estimate.
For each fixed $C,\gamma\ge0$ and $\epsilon>0$, apart from
$O(N^{1-c})$ unit inputs $x\le N$, every reverse path of length
$\le CL$ reaching gain at least $(1-\delta)L$ satisfies
$$
 b+\gamma e\ge (V_R(\gamma)-\epsilon)L                          \tag{7}
$$
for sufficiently small fixed $\delta>0$. Use (6) at a slightly smaller
slope on each stage, summing local charges and using superadditivity.
This applies to paths preserving units up to that crossing. In
particular a path reaching the fixed source satisfies the estimate,
using the endpoint deletion there for a nonunit source. Apply the
length identity of that proof at the crossing and subtract the
exception allowance. Taking one suitable $\gamma$ in the separation
formula proves the lower bound for (2), as well as the assertion
below threshold. In the latter case the lower bound can be made
larger than the prescribed $C$.

For the upper bound take a finite concatenation from Section 1 with
charged pair $(u,z)$, $z<\rho$. Use independent repetitions at each
stage as in the speed proof, fitting a whole number of concatenations
in $\lfloor s/(2\alpha)\rfloor$ inverse ups at bit index $s$.
Except on a fraction $O(e^{-cs})$, actual gain is at least $c's$
and doubling and exception counts are at most $u+\epsilon,z+\epsilon$
respectively times actual gain. This follows from concentration
of the charged vectors. Truncate at a record of maximal gain, which
only improves all three comparisons. The trit budget, positivity and
transfer arguments are identical. Stop at bit index below
$\zeta\sqrt{\log_2 N}$ on the band $[N,2N)$ with $\zeta$ chosen
small enough to absorb the quadratic finishing cost and its exceptions
in the desired tolerances. By mixing with a pair of rate below $\rho$,
arbitrarily small strict slack suffices to approximate $f_R(\rho)$.
This proves (2) after summing bands.
