# Sharp upper bound with a growing sublinear exception budget

Take $n$ uniformly in the octave $[2^L,2^{L+1})$, $L$ a positive
integer. Use
$$
 \alpha=\log_2 3,\quad \beta=1-\alpha/2,\quad
 c_0=\frac3{2-\alpha},\quad \kappa=1+\alpha c_0.
$$
For a path with $a$ upward operations and $b$ halvings let
$r=b-\alpha a$ be its gain and $d=b/2-a$ its saving. Then
$$
                 r=\beta b+\alpha d,\qquad
                 a+b=c_0 r-\kappa d.                         \tag{1}
$$
As in [the order upper bound](variable-upper.md) write $\tau_E$ for
the minimum total time to 1 subject to at most $E$ exceptions, using
$+\infty$ on failure.

**Theorem.** For every fixed $\epsilon>0$ and every sequence of
integer budgets $E=E(L)$ tending to infinity with $E=o(L)$,
$$
 \Pr\left(\tau_E(n)>c_0 L-(1-\epsilon)\kappa\sqrt{LE/\beta}\right)
                  \ll_\epsilon\exp(-c_\epsilon H(E))           \tag{2}
$$
with $c_\epsilon>0$ and $H(E)=\sqrt E$. One can take
$H(E)=\sqrt{E\ln E/\ln\ln E}$ for large $E$ using the
[common-divisor improvement](moment.md). For the opposite direction
see [the sharp lower bound](sharp-lower.md).

A path near the ordinary benchmark uses around $L/\beta$ halvings,
much more than the number of input bits available. We construct an
initial path on fresh bits and then **repeat the construction at a
smaller scale** by using coalescence with a comparison trajectory,
as in the order upper bound. A fixed number of repetitions depending
on the desired accuracy suffices. The key additional input is the
Brownian limit for finite optimization on fresh bits, used only for
the mean with a large **fixed** number of exceptions. This argument
is outside Lean.

## 1. Sharp savings on an initial segment

Let $W(b,k)$ maximize $b/2-a$ among paths through the $b$th halving
with at most $k$ exceptions, on a single input with fresh unbiased
bits. For fixed $k$, the [finite frontier theorem](frontier.md) and
the [Brownian estimates](brownian.md) give
$$
   \lim_{b\to\infty}\frac{\mathbb E W(b,k)}{\sqrt b}
                     = \tfrac12\mathbb E L_{k+1},
   \qquad \lim_{k\to\infty}\frac{\mathbb E L_{k+1}}{2\sqrt k}=1. \tag{3}
$$
The normalized saving $W(b,k)/\sqrt b$ has a uniform Gaussian upper
tail for fixed $k$ by [aggregation, (5)](aggregation.md#3-the-tail-estimate-for-all-exception-counts).
Its lower tail has the same property since ordinary continuation
is admissible.

Fix $0<\eta<1/20$, $u=1/5$, $0<p<1$. At scale $L$ use
$\lfloor\eta L\rfloor$ ordinary shortcuts, then $\lfloor uL\rfloor$
halvings with a policy using at most $e=\lfloor pE\rfloor$ exceptions,
then a further $\lfloor\eta L\rfloor$ ordinary shortcuts. Write
$J$ for the resulting number of halvings and $A$ for the up count.
For every $\xi>0$ we may arrange
$$
 (1-\xi)\sqrt{upLE}\ \le\ J/2-A\ \le\ C\sqrt{LE}
                                                              \tag{4}
$$
except with probability $O(\exp(-cE))$. Also write the resulting
state as
$$
           y_*=\frac{3^A n}{2^J}+Z_* .
$$
The same policy satisfies $\mathbb E\sqrt{Z_*}=O(1)$.

Indeed, choose $k$ sufficiently large and fixed using (3), put
$q=\lfloor e/k\rfloor$, and divide the middle part into $q$ blocks
of lengths differing by at most one. On each take the optimizer in
(3), breaking ties by any fixed word order. Each block length $b$
is asymptotic to $uL/q$ and tends to infinity. The choices use just
the low $b$ bits of the current state and leave the remaining bits
unbiased by the odd multiplier rule. Thus the savings across blocks
and the two ordinary portions are independent. Summing (3) gives
the lower bound in (4) in expectation with $\xi/2$ replacing $\xi$.
The upper bound in expectation follows from the same limit.
For the deviations, the Gaussian tails give
$$
 \mathbb E\exp\left(t\frac{W(b,k)-\mathbb E W(b,k)}{\sqrt b}\right)
               \le\exp(C_k t^2),\qquad |t|\le1,
$$
by Taylor expansion with a uniformly bounded exponential moment.
Use the exponential Markov inequality with parameter
$\pm c'\sqrt{E/L}$ on the unnormalized sum of the savings for small
enough fixed $c'>0$, since $Eb/L$ is bounded and each ordinary bit
has the same estimate at $b=1$. Choosing $C$ a little larger for the
upper deviation gives the claimed failure rate.

For the offset estimate, an ordinary shortcut sends offset $Z$ to
$(3^vZ+v)/2$ with $v$ a fresh fair bit. Its conditional expected
square root is bounded by $r_0\sqrt Z+1$,
$r_0=(1+\sqrt3)/(2\sqrt2)<1$. In a policy block with $b$ halvings,
the chosen up count is at most the ordinary up count for those same
bits. Thus the square root of the linear multiplier has conditional
mean at most $r_0^b$. The offset introduced in the block is
deterministically bounded by $3^b$ since there are at most $b$
ups. Subadditivity of the square root gives an upper bound
$r_0^b\sqrt Z+3^{b/2}$ for its conditional expectation after the
block. Thus before the final ordinary portion the expected square
root is at most $\exp(o(L))$, since $q\le L$ and $b=o(L)$. The
final $\lfloor\eta L\rfloor$ ordinary contractions give the
desired uniform bound.

## 2. Finite-stage induction

Keep $\eta,u$ fixed, and set
$$
 \lambda=1-\beta(u+2\eta),\qquad
 S_j=\sqrt{\frac{u(1-\lambda^j)}{1-\lambda}}\quad (j\ge0).
$$
We claim that for every fixed $j$ and every real $s<S_j$, the
following holds. Except on an event of probability $O(\exp(-c H(E)))$
there is a path to 1, beginning with at least $\lfloor\eta L\rfloor$
ordinary shortcuts, using at most $E$ exceptions in total, with length
$$
                       \le c_0 L-\kappa s\sqrt{LE}.            \tag{5}
$$
Constants may depend on $s,j,\eta$. The statement is along every
sequence with $E\to\infty$, $E/L\to0$. The case $j=0$ has $s<0$
and follows from [Section 1 of the order upper bound](variable-upper.md#1-ordinary-continuations-at-a-fresh-scale)
with $Y=2^L$ and $\delta=-\kappa s/2$, including the prefix
requirement and leaving room for $\log_2 n=L+O(1)$. That step uses the ordinary trajectory estimates
[timed.md](../audit/timed.md) and [coupling.md](../audit/coupling.md)
under the dependencies there.

Suppose the claim holds for $j$ and take $s<S_{j+1}$. Choose
$0<p<1$, $s'<S_j$ and $0<\xi<1/4$ such that
$$
                 s<(1-2\xi)\sqrt{up}+s'\sqrt{\lambda(1-p)}.   \tag{6}
$$
This is possible because the supremum over $p$ of
$\sqrt{up}+S_j\sqrt{\lambda(1-p)}$ equals
$\sqrt{u+\lambda S_j^2}=S_{j+1}$. This also holds at $j=0$
by letting $p$ tend to 1.

Use Section 1 with these parameters. On (4), the resulting $A$
belongs to the following interval with a margin of order $\sqrt{LE}$,
where $C$ has been chosen sufficiently large:
$$
        (1-2\xi)\sqrt{upLE}\le J/2-a\le 2C\sqrt{LE}.          \tag{7}
$$
For each integer $a$ in (7) define $r_a=J-\alpha a$,
$Y_a=2^{L-r_a}$. Uniformly on this interval,
$$
        L-r_a=\lambda L+O(\sqrt{LE}),\qquad 0.01L<r_a<0.1L
$$
for large $L$. For any fixed $a$ and nonnegative integer
$l\le\exp(H(E))+2$, consider
$$
                 y_{a,l}=\left\lfloor 3^a n/2^J\right\rfloor+l .
$$
It lies in $[Y_a/2,3Y_a]$ and each atom has probability at most
$2/Y_a$ by counting preimages.

Apply the induction hypothesis to the bounded number of integer
octaves meeting $[Y_a/2,3Y_a]$, with $s'$ and budget $E'=E-e$.
Their logarithmic scales $L'$ satisfy $L'=L-r_a+O(1)$.
Since $H(E')\sim\sqrt{1-p}\,H(E)$, for some fixed $\gamma>0$
the failure probability of a comparison input $y_{a,l}$ is at most
$O(\exp(-\gamma H(E)))$. This uses the marginal bound above,
with all constants uniform over $a,l$ because $E'\to\infty$ and
$E'/L'\to0$ uniformly. On success, the continuation has length
at most $c_0 L'-\kappa s'\sqrt{L'E'}$ and starts with at least
$h=\lfloor\eta L/2\rfloor$ ordinary shortcuts.

Suppose we have one successful comparison input $y_{a,l}$ from
which the ordinary trajectory merges with that from $y_*$ through
$h$ shortcuts with equal cumulative up counts, including $a$ and
$A$ respectively. Equality at the start counts as merger. By the
same accounting as in [the order upper bound](variable-upper.md#3-comparison-inputs-and-physical-time),
the actual path through merger and along this continuation thereafter
uses at most $e+E'=E$ exceptions and has length at most
$$
 \begin{aligned}
  J+a+c_0 L'-\kappa s'\sqrt{L'E'}
     &=c_0 L-\kappa(J/2-a)-\kappa s'\sqrt{L'E'}+O(1)\\
     &\le c_0 L-\kappa\left(
            (1-2\xi)\sqrt{up}+s'\sqrt{\lambda(1-p)}+o(1)
                                             \right)\sqrt{LE}.
 \end{aligned}
$$
Here (1) applies to $J,a$, and $L'/L\to\lambda$,
$E'/E\to1-p$. This gives (5) by (6) and retains the prescribed
initial ordinary shortcuts from Section 1.

## 3. Ensuring a successful comparison

For completeness, apply the two grid choices of
[the order upper bound](variable-upper.md#4-how-many-comparison-inputs-need-testing)
with this stage's $\gamma>0$. Fix
$D>10/\gamma$ and $0<\nu<\min(1,\gamma/4,1/(8D))$.

* When $H(E)\ge D\ln L$, take all integer $a$ in (7) and
  $0\le l\le\lceil\exp(\nu H(E))\rceil+1$. The number of tests is
  $O(L\exp(\nu H(E)))$, so the total failure probability is still
  $O(\exp(-\gamma H(E)/2))$. By the square-root moment in Section 1
  we have $Z_*\le\exp(\nu H(E))$ outside probability
  $O(\exp(-\nu H(E)/2))$. Thus on (4) the actual input $y_*$ is
  one of the tested $y_{A,l}$ and merger is immediate.
* When $H(E)<D\ln L$, take $l=0$ and test all multiples of
  $M=\lfloor\sqrt L\exp(-\nu H(E))\rfloor$ in (7), where
  $M\ge L^{3/8}/2$. There are $O(1+\sqrt E\exp(\nu H(E)))$ tests,
  again costing failure probability $O(\exp(-\gamma H(E)/2))$.
  On (4) take the multiple immediately at or below $A$, which
  belongs to the grid since $M=o(\sqrt{LE})$. Condition just on
  the low $J$ bits of $n$ and write $n/2^J=x+\omega$ with $x$
  integral and $\omega\in[0,1)$. The next $h$ bits of $x$ are fair
  since $J+h<L$. The two states
  $3^A(x+\omega)+Z_*$ and $3^a(x+\omega)-\{3^a\omega\}$
  have known offsets, where braces denote fractional part.
  The [pair estimate](merge.md#survival-of-a-pair-with-different-initial-counts)
  gives conditional failure probability for merger through $h$
  at most $O((1+M+Z_*^{1/4})/\sqrt L)$. Averaging on the prefixes
  satisfying (4) gives $O(\exp(-\nu H(E)))$ by Section 1.

We only use the union bound between failure of the fixed-input tests
and failure of merger for the selected input. Together with (4) these
estimates close the induction. Finally
$$
      \lim_{\eta\downarrow0}\lim_{j\to\infty} S_j
            =\lim_{\eta\downarrow0}\sqrt{\frac u{\beta(u+2\eta)}}
            =\frac1{\sqrt\beta}.
$$
For (2), take $\eta$ sufficiently small and then $j$ sufficiently
large for $(1-\epsilon)/\sqrt\beta<S_j$. All parameters are fixed
before letting $L$ grow.
