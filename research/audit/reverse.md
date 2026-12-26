# Explicit numerical bounds for reverse speed and its exception threshold

Let $\nu,c_{\rm rev}$ and $\rho_*$ be the constants of the
[reverse speed](../reverse/speed.md) and
[reverse tradeoff](../reverse/tradeoff.md) theorems. The former
speed counts **forward** operations from a fixed source to a typical
target coprime to 3, per natural logarithm of the target. The latter
threshold counts ups at even inputs on logarithmic-length paths in
this direction, per binary logarithm. Our bounds are
$$
 \boxed{\quad 0.7794<\nu<0.885,\qquad 3.186<c_{\rm rev}<3.89,
                  \qquad 0.245<\rho_*<0.375 .\quad}            \tag{1}
$$
The numerical bounds on the policy constants use finite arithmetic
without any covering assumptions. Interpretation as typical speeds
uses the proofs just cited. This is computer-assisted work outside
Lean.

## 1. Lower bounds from forbidden factors

Write $a,b$ for counts of inverse ups and doublings, respectively.
As in the tradeoff proof put $\alpha=\log_2 3$ and
$e=\sum_{\rm runs}\lfloor l/2\rfloor$ over the lengths $l$ of runs
of inverse ups. This surrogate exception count is unchanged under
reversing the word.

In **forward letter order**, use the code, affine map and equivalence
relation of [canonical.md](canonical.md). For each fixed affine map
and pair of counts choose one representative. A legal reverse word
on a ternary unit, preserving units throughout, can be replaced by
an equivalent one. Indeed its endpoint $(2^b x-c)/3^a$ is unchanged
and integral. Nonintegrality at any intermediate step would leave
a denominator divisible by 3 and this would persist. Nor could a
multiple of 3 occur among the intermediate integers, since then
no further inverse up would be possible and the endpoint would be
a multiple of 3. These arguments apply on integer representatives
of ternary residues and require no positivity test.

For each of the following conventions the verifier proves an absolute
bound on the sum of weights
$$
                         d^b s^a y^e                            \tag{2}
$$
of the representatives of any **one** total length.

* **Speed.** Choose the lexicographically largest representative.
  Take $d=61809/100000,\ s=485/1000,\ y=1$. Use the same forbidden
  factors and automaton as in the [forward check](canonical.md#computation).
* **Exceptions.** Minimize $e$, breaking ties by the smallest
  lexicographic code. Take $d=35127/100000,\ s=7/4,\ y=7/500$.
  Generate the forbidden factors through length 22 as follows.
  Group candidate words of one length by $(b,c)$, so the words
  in each group are equivalent. For each of the four pairs of
  surrounding run parities, keep a word minimizing the run charge
  of the factor extended by those parities, again breaking ties by
  smallest code. Forbid each candidate kept for **none** of the
  four choices.

The second rule is valid because the change in run charge on
replacement depends only on the parities of the surrounding
consecutive up runs. Replacing a run of $2m+p$ outside letters
at one side by $p$ letters, $p\in\{0,1\}$, subtracts $m$ from
both costs. A zero bit at that side in the verifier is a separator.
Reversal of the order used to sum the internal run charges also
makes no difference. In every surrounding word a forbidden factor
therefore has an equivalent replacement strictly better in the
stated order. The candidate generator may omit any words. For
efficiency it omits words whose prefix or suffix of length one less
has been discarded.

To verify (2) use the forbidden-factor automaton, tracking in
the second case also $p\in\{0,1\}$, the current up-run parity,
initially 0. For each nonrejecting state $j$ write $j_D,j_U$ for
its two transitions before updating $p$. The check constructs
a strictly positive integer potential $V$ on nonrejecting states,
zero on rejection, satisfying there
$$
        d V(j_D,0)+ s y^p V(j_U,1-p)\le V(j,p).
$$
Dropping $p$ is valid when $y=1$. Summing inductively gives the
asserted bound because the final potential is at least 1 on
surviving words.

Every fixed reverse word with $a$ inverse ups is legal on at most
one residue modulo $3^a$. Under unbiased trits with a specified
first unit trit, this event has probability at most $3^{1-a}$.
For the first check, if $b\le0.7794a$ each weight is at least
$(d^{0.7794}s)^a$. Thus the probability that any such word works
is $O((1+a)(3d^{0.7794}s)^{-a})$, exponentially small by the
power checks below. The same holds with a slightly larger
coefficient, proving $\nu>0.7794$.

For the second check repeat an arbitrary retained policy of
[the reverse tradeoff](../reverse/tradeoff.md#1-policies-and-run-counts)
$j$ times with its resets, giving $ja$ inverse ups. Write
$B=2+\mathbb E b$, $E=\mathbb E e$ for the charged doubling
and exception means per copy. The selected word can be replaced
by its representative without increasing either count. Hence
the expected sum of $d^{b'}y^{e'}$ over legal representatives
with $ja$ inverse ups and length up to $Cj$ satisfies
$$
              d^{jB}y^{jE}\ \le\ \mathbb E\sum d^{b'}y^{e'}
                        \ \ll\ (1+j)(3s)^{-ja}.
$$
Here $C$ bounds length per copy and the first inequality is Jensen's
inequality, using that actual doublings are bounded by the charged
ones. The upper bound uses (2) and the residue test. Taking logs and
letting $j$ grow gives, with $G=\alpha a-B>0$ and
$D=\ln(3s)/\alpha$,
$$
     \ln(1/y)\, E/G\ \ge\ D+(D+\ln d) B/G\ \ge\ D
                                        > 0.245\ln(1/y).
$$
This proves the strict lower bound for $\rho_*$ since that infimum
can be taken on individual retained policies.

## 2. Upper bounds by twelve-trit lookahead

Take a starting unit with first trit 1, higher trits unbiased,
and initial parity indicator $p=0$ corresponding to the even
start after a reset. View $p$ as the parity of the unbroken run of
inverse ups so far. At each step the policy sees $p$ and just the
low 12 trits $x$ of the current state. For $0\le b\le11$ doublings
put $m=3^{12}$ and $j=2^b x\bmod m$, taken in $[0,m)$. An inverse
up is legal with unit output exactly when $j\bmod9$ is 4 or 7.
Take such an action. Its exception indicator is $q=p\,1_{\{b=0\}}$,
the new parity indicator $1-q$, and the next window is
$$
               \lfloor j/3\rfloor + t\,3^{11},
                \qquad t\ \text{uniform on }\{0,1,2\}.
$$
Indeed the higher trits before this action are unbiased given
the current window and the past windows and decisions. They are
transformed by multiplication by $2^b$ and addition of a known
integer, preserving uniformity. This also gives the induction for
the following action. All the statements can be taken at finite
precision sufficient for the windows under discussion.

For each of
$$
            (\gamma,\ell)=(0,0.885),\qquad (8/3,1.58)
$$
the verifier finds a bounded integer potential $V$ satisfying,
at all unit windows and both parities, for **some** such action,
$$
 b+\gamma q+
 \frac{\sum_{t=0}^2 V(\lfloor j/3\rfloor+t\,3^{11},1-q)
                          -3V(x,p)}{90000}<\ell.
$$
Choose a minimizing action, using fixed tie breaking. Since the
inequalities are strict on a finite set, telescoping proves
$\mathbb E(b_{\rm total}+\gamma e_{\rm total})\le(\ell-\epsilon)a+O(1)$
through $a$ inverse ups, for some $\epsilon>0$. The variance is
irrelevant.

The rule may see $a+11$ trits in all when used for $a$ actions.
To meet the exact trit budget of the policy definition, append
11 greedy inverse ups, costing at most 33 doublings and 11
exceptions, seeing in all at most $a+12$ trits. Include the charged
initial reset too. All these costs are bounded. For the first
potential this proves $\nu<0.885$, by the definition of $\nu$ and
the same construction starting after a reset from either unit
trit. For the second potential the resulting policy has
$B+(8/3)E<\alpha(a+11)$ for sufficiently large $a$, since
$\alpha>1.58$. In particular the gain is positive and
$E/(\alpha(a+11)-B)<3/8$, proving the upper threshold bound.

## 3. Reproduction

From the repository root in Bash, with several GiB free for the
search in [rewrites.cpp](rewrites.cpp), run

~~~sh
set -eu -o pipefail
mkdir -p scratch/review
for name in rewrites weighted ternary; do
  g++ -O3 -std=c++17 -Wall -Wextra research/audit/$name.cpp -o scratch/review/$name
done
g++ -O3 -std=c++17 -Wall -Wextra -DREVERSE_SPEED research/audit/pressure.cpp \
    -o scratch/review/reverse-pressure
scratch/review/rewrites | scratch/review/reverse-pressure
scratch/review/weighted
scratch/review/ternary
python3 - <<'PY'
from fractions import Fraction as F
assert F(3*48500,100000)**10000 * F(61809,100000)**7794 > 1
assert F(17794,10000) > F(3186,1000)*(F(1098613,10**6) - F(7794,10000)*F(693147,10**6))
assert F(1885,1000) < F(389,100)*(F(1098612,10**6) - F(885,1000)*F(693148,10**6))
assert 2**317 > 3**200 and 2**79 < 3**50
assert F(21,4)**200*F(35127,100000)**317>1
assert F(21,4)**40000*F(7,500)**(317*49)>1
PY
~~~

The comparisons for $c_{\rm rev}=(1+\nu)/(\ln3-\nu\ln2)$ use the
enclosures of the two logarithms by adjacent multiples of $10^{-6}$.
For instance use the first 20 terms of
$\ln x=2\sum_{k\ge0}u^{2k+1}/(2k+1)$, $u=(x-1)/(x+1)$,
and bound the remainder by $2u^{41}/(41(1-u^2))$.

Observed output, with the script silent on successful comparisons,

~~~text
states 473513
verified at 217
states 47412
verified at 40
penalty 0 iteration 45 maximum 79648
penalty 80000 iteration 52 maximum 142188
~~~

[pressure.cpp](pressure.cpp) and [weighted.cpp](weighted.cpp) use
[automaton.hpp](automaton.hpp) with the arithmetic bounds and
failure links of [the forward check](canonical.md#computation).
The weighted check caps potentials at $10^{13}$, with the larger
weighted sum at most $210127\cdot10^{13}<2^{64}$. The speed check
keeps its cap of $10^{14}$ and its weight sum is at most
$110309\cdot10^{14}<2^{64}$. In [ternary.cpp](ternary.cpp) the
input potential has magnitude $\le10^7$, and the updates and tests
have magnitudes below $10^8$ apart from sentinels of magnitude
$10^9$, safely within signed 32-bit arithmetic. The potential
averaging and rounding choices only propose candidates. All
inequalities are checked directly with integers before success.
