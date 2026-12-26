# Sharp lower bound on total length with a sublinear exception budget

Use
$$
 \alpha=\log_2 3,\qquad \beta=1-\alpha/2,\qquad
 c_0=3/(2-\alpha),\qquad \kappa=1+\alpha c_0 .
$$
Write $\tau_E(n)$ for the shortest length under at most $E$
exceptions, allowing infinity. For an integer $L$ sample $n$
uniformly from $[2^L,2^{L+1})$. Let $E=E(L)\to\infty$, $E=o(L)$
be integers.

**Theorem.** For every fixed $\epsilon>0$,
$$
 \Pr\left(\tau_E(n)<c_0 L-(1+\epsilon)\kappa\sqrt{LE/\beta}\right)
                  \ll_\epsilon \exp(-c_\epsilon E).              \tag{1}
$$
Together with the [matching upper construction](sharp-upper.md),
this gives the convergence in probability
$$
             \boxed{\displaystyle
   \frac{c_0 L-\tau_E(n)}{\sqrt{LE}}\longrightarrow
                    \frac{\kappa}{\sqrt\beta}.}                 \tag{2}
$$
Here $c_0 L$ can equivalently be replaced by $(3/\ln(4/3))\ln n$.
The constant agrees with [the small-rate limit of the tradeoff
curve](sharp-finite.md#4-the-exact-small-budget-coefficient), since
$\kappa=(1+\alpha)/\beta$. The order of the limits matters, so we
give a direct argument with changing budgets.

The lower bound uses the [sharp finite estimate](sharp-finite.md),
including its Brownian inputs, and the
[variable-budget transfer](variable-lower.md). It uses no upstream
covering. It is outside Lean.

## A transfer estimate retaining the leading constant

As in [the variable-budget lower estimate](variable-lower.md), let
$T=\sqrt{LE}$, $\delta=1/200$, $s_i=(1-\delta)^i L$, $r_i=L-s_i$,
$t_i=\lfloor s_i/4\rfloor$ and $D=100000$. Use indices with
$s_i\ge uT/2$ where $u>0$ is a fixed constant. At cumulative counts
$(a,b)$ put $d=b/2-a$ and $r=b-\alpha a$. Consider a state
$$
         Y=3^a n/2^b+Z\in\mathbb Z,\qquad 0\le Z\le D.
$$

Fix a small $\eta\in(0,1/10)$. For each $i$ and integral
$0\le b\le c_0 L$ test **all** $a\ge0$ integral with
$r\in[r_i,r_{i+1}]$ and all such $Z$. Call $(i,b)$ bad if any
continuation from one of the tested states, through $\ell$ halvings
with $1\le\ell\le t_i$, $p$ ups and $e\le E$ exceptions, has
$$
 \ell/2-p>
   (1+\eta)\sqrt{\ell e}+K_\eta e
   +5\eta\sqrt{s_i E}
   +C_\eta\sqrt{s_i\big(i+1+\ln(1+|d|/\sqrt L)\big)}.           \tag{3}
$$
End the continuation immediately after a halving. The positive
constants $K_\eta,C_\eta$ may depend on $D,\eta$.

**Claim.** Except on probability $O_{\eta,u}(\exp(-c_\eta E))$,
$(0,0)$ is not bad and every $i$ has fewer than $s_i/2000$ bad
times $b$.

For fixed $i,b$, bin $a$ by $k=\lfloor (a-b/2)/w\rfloor$ with
$w=\lfloor\eta\sqrt{s_i}\rfloor$. Use horizons
$$
 t'=\lceil m\eta^2 s_i\rceil,\qquad
 1\le m\le\lceil1/(4\eta^2)\rceil .
$$
For each $\ell$ choose the least such $t'\ge\ell$. Then
$\eta^2 s_i\le t'\le s_i/3$ for large $L$ and
$t'-\ell\le\eta^2s_i+1$. The transfer from
[Section 2 of the variable-budget proof](variable-lower.md#2-transferring-to-many-possible-record-positions)
applies for each bin. Indeed smoothing $n$ by an independent real
uniform subtraction and using the least exponent in the bin gives
all tested states as a family of exponent span $\le w\le\sqrt{t'}$,
offsets in $[0,D+1]$, and a fresh integer part whose low $t'$ bits
have density at most twice the unbiased one. This last bound uses
the interval length at least $2^{(1-\delta)s_i}$.

Apply [the sharp finite bound (1)](sharp-finite.md) with tolerance
$\eta$ and this $t'$, also allowing the maximum through earlier
halvings by the factor-two ordinary extension argument in
[variable-lower.md, Section 1](variable-lower.md#1-a-finite-maximal-estimate).
The change in the leading term is at most
$$
 (1+\eta)\big(\sqrt{t'e}-\sqrt{\ell e}\big)
 \le 3\eta\sqrt{s_i E}
$$
for large $L$. Put $d_*=(|k|-1)_+w$, a lower bound for $|d|$ in
the bin. Choose the tail parameter
$$
         y=\eta\sqrt E+C_\eta
                        \sqrt{i+1+\ln(1+d_*/\sqrt L)} .
$$
Since $y\sqrt{t'}$ is covered by the remaining terms of (3), the
failure probability for this bin, horizon and $e$ is at most
$$
 O_\eta\left(e^{-c_\eta E-10i}
                 (1+d_*/\sqrt L)^{-10}\right)
$$
by taking $C_\eta$ sufficiently large. Sum over $O_\eta(1)$ horizons
and $E+1$ budgets, absorbing the polynomial in $E$ by reducing
$c_\eta$. Summing over bins costs $O_\eta(\sqrt{L/s_i})$. As in
the earlier proof, Markov's inequality over $b$ and the geometric
sum over $i$ prove the claim.

## Summing the bounds without losing the constant

Assume the good event in the claim and suppose a path violates (1)'s
length bound. Take $u=\epsilon\kappa/(4c_0\sqrt\beta)$, reducing
$\epsilon$ at the start if necessary so that $u<1$. Since
$$
                     a+b=c_0r-\kappa d,
$$
the saving $d$ exceeds $(1+\epsilon/2)T/\sqrt\beta$ at the first
passage to $r\ge L-uT$. Such a passage exists since the final ratio
is at least $n$. Stop at the first record of $r$ with
$d\ge(1+\epsilon/2)T/\sqrt\beta$. Its gain $r_*$ is at most
$L-uT+1<L$, and every earlier record has fewer than $c_0(L-r)$
operations remaining.

As in [the earlier proof's Section 3](variable-lower.md#3-applying-the-tests-along-a-path),
use the ordered list consisting of the initial point, one good record
per full band ending at or before $r_*$, then this stopping record.
Here the same counting of first passages applies with
$s_i\ge uT-1\gg_u\sqrt L$ in the full bands. The available cost bound
$c_0(L-r)$ is unchanged, so the argument gives more than $s_i/2000$
marks with $Z\le D$ per full band. Every segment with positive
saving increase has $\ell\le t_i$ in the band of its start, since the
gain increase is at most $2\delta s_i$ while
$r=\beta b+\alpha d$.

Let $P$ be the sum of positive increases of $d$ in this list, so
$P\ge(1+\epsilon/2)T/\sqrt\beta$ and $|d|\le P$ along the list.
Sum (3) as an upper bound on the positive increases. Crucially the
segments are disjoint, so their exception counts sum to at most $E$
and their halving counts sum to at most $L/\beta$. The latter
bound uses $r_*<L$ and $d>0$ at the stopping record. Hence by
Cauchy–Schwarz and the geometric sums, with at most two uses of
band zero,
$$
 P\le (1+\eta)\sqrt{LE/\beta}+K_\eta E
        +C'\eta\sqrt{LE}
        +C'_\eta\sqrt{L\left(1+\ln(1+P/\sqrt L)\right)} .
$$
Here $C'$ is absolute, independent of $\eta$. First this implies
$P/\sqrt L=O_\eta(\sqrt E)$ by using $\ln(1+v)\le v$. Thus the last
term is $o_\eta(\sqrt{LE})$ since $E\to\infty$, and $K_\eta E$ is
also negligible since $E=o(L)$. Taking $\eta$ small enough in terms
of $\epsilon$ gives a contradiction for all sufficiently large $L$.
This proves (1).
