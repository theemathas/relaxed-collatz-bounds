# A sharp moderate deviation estimate with a moving lower barrier

This note sharpens the first two rows of [the timed bounds](timed.md). We keep natural logarithms. Put

$$
 L=\ln X,\quad z=\ln Z,\quad \lambda=\ln(4/3),\quad c=3/\lambda,\quad
 H(L)=cL+\epsilon\sqrt L f(L)
$$

where $\epsilon>0$ is fixed, and $f(L)=\ln(2+L)$ or $f(L)=L^\theta$ with $0<\theta<1/2$. For the ordinary map $C$ with one operation per step, define

$$
 M_f(n)=\min_{0\le i\le H(\ln n)}C^i(n),\qquad
 D_f(Z)=\sup_{N\ge1} N^{-1}\#\{n\le N:M_f(n)>Z\}.
$$

**Theorem.** As $Z\to\infty$,

$$
 -\ln D_f(Z)\sim I_*(z),\qquad
 I_*(z)=\inf_{L>0} I(L,z),\qquad
 I(L,z)=\frac{\lambda}{4L}
 \left(\frac{3z+\lambda\epsilon\sqrt L f(L)}{\ln 6}\right)^2.
 \tag{1}
$$

For the logarithmic $f$ this gives $I_*(z)\sim \lambda^3\epsilon^2(\ln z)^2/(\ln6)^2$. For the power case the minimum is attained at $L=(3z/(2\theta\lambda\epsilon))^{1/(1/2+\theta)}$.

The event is a delayed visit during ordinary motion. It concerns neither the unlimited-time minimum nor optimal relaxed paths. The proof uses [joint ternary mixing and the integer lift](resampling.md), including Tao's Proposition 7.3, and [the grid coupling](coupling.md). The remaining arithmetic and counting arguments are given below. Our exponential change of measure on a short interval has bounded second moment, allowing the fair mixing estimate to be used.

## 1. The scales of interest

Write

$$
 \Delta=\frac{3z+\lambda\epsilon\sqrt L f(L)}{\ln 6},\qquad I=I(L,z)=\frac{\lambda\Delta^2}{4L},\qquad T=I_*(z).
$$

For powers, (1)'s minimizer follows by differentiation. In the logarithmic case, take $L=z^2$ for the upper estimate on the infimum. Any $L$ giving at most twice that value has $\sqrt L\gg z/\ln z$ and hence $\ln(2+L)\ge(2-o(1))\ln z$. This gives the stated equivalent. In both cases $\ln z=o(T)$ and $T=o(z)$.

For each fixed $M>1$, uniformly on the range $I\le M T$,

$$
 z=o(L),\quad \ln L=O(\ln z),\quad
 \ln L=o(I),\quad r_0=L/I\ge L^\kappa                         \tag{2}
$$

for some $\kappa>0$. Indeed $L\gg z^2/T$ and $f(L)^2=O(T)$. Thus $\Delta=o(L)$, $I=o(\Delta)$ and $z\gg\ln L$ there. We will show an upper probability bound $\exp(-(1-o(1))I)$ for the event on odd dyadic inputs $x\in[X,2X)$ throughout this range. We will count inverse words from a suitable terminal interval for the matching lower bound on the supremum. Other scales have a negligible bound for large enough $M$.

For a positive odd input, $B_k$ counts the halvings in the first $k$ Syracuse iterates, whose physical cost is $k+B_k$. We also use the shortcut clock, on which one unit means a halving preceded by one up if and only if necessary. A shortcut interval with $a$ up steps and $b$ halvings costs $a+b$ and has log ratio $b\ln2-a\ln3$.

## 2. A transfer estimate at small exponential tilt

Take an integer $r\asymp L/I$ and fix a large constant $C_0$. All constants in the following construction are fixed before $L$ tends to infinity. For a positive integer letter $a$ put

$$
 p_t(a)=2^{-a}\exp(t(a-2)-\psi(t)),\qquad
 \psi(t)=\ln\sum_{a\ge1}2^{-a}\exp(t(a-2))=t^2+O(|t|^3).
$$

The expansion follows by mean 2 and variance 2. We allow $|t|\le C_1/\sqrt r$ with $C_1$ fixed. For a word $w=(a_1,\ldots,a_j)$ use product weights $p_t(w)$ and write

$$
 s_i=a_1+\cdots+a_i,\qquad
 b(w)=s_j,\quad \omega(w)=3^j2^{-s_j},\quad V(w)=\sum_{i=1}^j3^{i-1}2^{-s_i}.
$$

Words are in reverse chronological order, starting at the terminal state. Concatenation satisfies $V(uv)=V(u)+\omega(u)V(v)$. If $y$ is positive odd then $V(w)\equiv y\bmod 3^j$ means precisely that $w$ can be followed backwards from $y$ in the Syracuse graph. This follows by the backward induction in [Lemma 2](resampling.md#2-an-integer-lift-on-one-dyadic-interval), with the order already reversed. The resulting odd start is $(y-V(w))/\omega(w)$.

For functions $g$ of residues modulo $3^\ell$, use normalized counting measure in $L^1$ and take the supremum in $L^\infty$. Regard a function on a coarser modulus as a function on a finer one by reduction. Define

$$
 \bigl[\mathcal T_w g\bigr] (y)=3^j p_t(w)\,
 {\bf1}_{y\equiv V(w)\bmod 3^j}\ g((y-V(w))/\omega(w)).
$$

The result is defined modulo $3^{j+\ell}$, and the argument of $g$ is used only where defined. Then $\mathcal T_{uv}=\mathcal T_u\mathcal T_v$ and $\|\mathcal T_w g\|_1=p_t(w)\|g\|_1$. Denote the sum of the operators over a set of words of a common length by the same symbol with the set as subscript. Write $\mathcal T^{(j)}$ for the unrestricted length-$j$ sum and $\rho_j=\mathcal T^{(j)}1$.

### Three estimates

First, for every $A>0$,

$$
 \|\rho_{2r}-\rho_r\|_1\ll_A L^{-A}.                             \tag{3}
$$

Indeed $\rho_r$ is the projection to precision $r$ since the later terms of $V$ vanish there. For the fair law the joint mixing estimate keeps the total $s_{2r}$ exactly. Multiplication by $\exp(t(s_{2r}-4r)-2r\psi(t))$ changes to $p_t$. Its second moment under the fair law is $\exp(2r(\psi(2t)-2\psi(t)))=O(1)$. Cauchy–Schwarz applied over the totals to the conditional discrepancy, which lies in $[0,2]$, loses at most a square root. Equation (2) then proves (3).

Second, suppose a collection of length-$j$ words has fixed total $b$, $V(w)\le B$, and $p_t(w)\le R 2^{-b}$. Then

$$
 \|\mathcal T_{\rm collection}g\|_\infty
 \le R(B+3^\ell 3^j2^{-b})\|g\|_1.                              \tag{4}
$$

For fixed output residue $y$ and input residue $u\bmod 3^\ell$, the positive integers $2^b V(w)$ are distinct by the reconstruction in [the mixing proof](resampling.md#1-joint-ternary-mixing). They are at most $2^b B$ and all congruent to $2^b y-3^j u$ modulo $3^{j+\ell}$. Thus there are at most $1+2^b B/3^{j+\ell}$ possibilities. Multiply by $3^j R 2^{-b}$ and sum over $u$.

Third, for a length-$r$ word sampled with $p_t$, we have
$\mathbb E_t V(w)^{1/2}=O(1)$. Indeed $\mathbb E_0(3\,2^{-a})^{1/2}<1$ by strict concavity since $\mathbb E_0 3\,2^{-a}=1$. The inequality has uniform slack for small $|t|$. Sum the geometric bounds for the square roots of the terms.

### Restricting blocks

Each block below has $r$ letters. Fix constants $D_0,K$ large. A block is allowed when

$$
 |b(w)-2r|\le D_0\sqrt{r\ln L},\qquad V(w)\le e^{0.01r}.
$$

Among allowed blocks call one normal when $V(w)\le L^{C_0}$, and heavy otherwise. Call a string of blocks admissible when all are allowed, the first block in reverse order is normal, and no $K$ consecutive blocks are heavy. For $j\ge1$ let $\mathcal A_j$ be the transfer sum over admissible strings of $j$ blocks, and let $\mathcal A_0$ be the identity. We claim that with $D_0,K$ sufficiently large in terms of $C_0,C_1$, for $j\le 20 L/r$,

$$
 \|\mathcal A_j1\|_\infty\le L^{C_0+4},\qquad
 \|\mathcal A_j1-\mathcal A_{J_0}\rho_r\|_\infty\le L^{-10}
       \quad(j>J_0)                                           \tag{5}
$$

for a fixed $J_0$ depending on the constants. Increasing $D_0,K$ is allowed. The power of $L$ in the first bound is independent of both.

For any sufficiently large fixed $A$ the rejected mass of one block is $O(L^{-A})$ by the square-root moment and the exponential Markov bound for the total, taking $D_0$ large. For example the fair exponential moment gives an exponent $-c'D_0^2\ln L$ for the sum tail for large $L$, and Cauchy–Schwarz handles $p_t$. The probability of $K$ independent heavy blocks is $O(L^{-A})$ by the square-root moment if $K$ is large. We choose $A>10C_0+100$.

Every allowed block has $\omega\le e^{-0.2r}$. A **fixed** number $s$ of allowed blocks beginning in a normal one has $V\le 2L^{C_0}$ by the geometric decay of earlier slopes in the concatenation rule. At fixed $s$, their weights are bounded by $2^{-b}\exp(O_{s,D_0,C_1}(\sqrt{\ln L}))=2^{-b}L^{o(1)}$ for total $b$. There are $O_s(L)$ possible totals. Hence (4) implies for any such collection

$$
 \|\mathcal T_{\rm collection}g\|_\infty\le L^{C_0+2}\|g\|_1
 \quad\text{if }\ell\le s r/10.                               \tag{6}
$$

In particular this controls $\mathcal A_s 1$ for every fixed $s$.

Choose $G=20(K+2)$, $J_0=G+3K+10$. For $j\ge G+K$ let $M_j=\max_{i\le j}\|\mathcal A_i1\|_\infty$. Then for $\ell\le(K+2)r$,

$$
 \|\mathcal A_j g\|_\infty\le K M_j L^{C_0+2}\|g\|_1.            \tag{7}
$$

In any admissible string there is a normal block in the $K$ positions beginning $G+K-1,G+K-2,\ldots,G$ blocks from the end, counting the chosen block in the distance. For each such position split just before it and drop the dependence across the split for an upper bound with $|g|$. Apply (6) on the final string, and the definition of $M_j$ on the first string. Sum over possible splits.

To compare $\mathcal A_{j+1}\rho_r$ with $\mathcal A_j\rho_r$, first append an unrestricted block to the $j$-block strings. The discrepancy is $\mathcal A_j(\rho_{2r}-\rho_r)$, bounded by (3) and (7). Rejecting a disallowed last block incurs a term bounded by (7) applied to its transfer of $\rho_r$, of $L^1$ norm $O(L^{-A})$. Rejecting a newly completed run of $K$ heavy blocks costs at most

$$
 \mathcal A_{j+1-K}(\mathcal T_{\rm heavy})^K\rho_r
$$

pointwise, where the inner function has precision $(K+1)r$ and mass $O(L^{-A})$. Use (7) again. For $j\ge J_0$ these errors together have supremum at most $L^{-A+C_0+4}M_j$. The same estimate compares $\mathcal A_{j+1}1$ with $\mathcal A_j\rho_r$, since only the two rejections occur there. Telescope from $J_0$ and use (6) for $\mathcal A_{J_0}\rho_r$. The supremum bound in (5) follows by induction, since there are at most $20L$ increments and the earlier fixed lengths are covered by (6). The same error sum gives the second estimate in (5).

The restriction on runs of heavy blocks plays two roles. Smoothing in (7) pays only for a bounded initial real offset. In the error terms a discarded run has the product of $K$ small probabilities. This separates the two costs despite the slow tail of a single real offset.

## 3. Control of disjoint intervals in a true orbit

Take odd $x$ uniform in $[X,2X)$ with $L=\ln X$ large. Stop ordinary motion upon first reaching $[1,Z]$. Assume $2X>Z$ and $\ln L=o(z)$ for now. Fix $U\ge\ln L$ with $U=o(z)$. For an interval of $b\ge1$ shortcut steps containing $a$ up steps put
$$
 E(a,b)=(b-2a)^2/b.
$$

Use the stages from [the timed proof](timed.md#a-concentration-estimate-with-a-fixed-lower-barrier). At each start $w>Z$ set $s=\lfloor\log_2 w\rfloor$, $h=\lfloor s/2\rfloor$. End the stage at the first of a hit to $[1,Z]$ or log ratio $b\ln2-a\ln3\ge \lambda h/4$. At a good start require that among the next $h$ shortcut steps **every** collection of $m\ge1$ disjoint nonempty intervals satisfies

$$
 \sum E(a_i,b_i)\le C_2(U+m\ln L).                               \tag{8}
$$

The probability of any bad stage is $O(e^{-10U})$ with a sufficiently large absolute $C_2$.

In fact for a uniform residue modulo $2^h$ the parity word is uniform. A fixed count $a_i$ on an interval of length $b_i$ has probability at most $\exp(-E(a_i,b_i)/2)$ by the fair-bit tail bound. Multiply over disjoint intervals and sum over at most $(C L)^{3m}$ lists of endpoints and counts when $s=O(L)$. This gives a bad fraction $O(e^{-20U})$ by choosing $C_2$ large.

To pass to true stage starts, (8) with $m=1$ implies the threshold is reached by $h$ steps unless we have already hit $[1,Z]$, since $U=o(z)$ and $s\gg z$. Completed threshold stages end at record ratios $R$ relative to the original input. At a record after $b$ halvings the current value is $x/R+O(b)$ by summing normalized offset increments. Locally, after a threshold stage the next value is at most $w e^{-\lambda h/4}+O(s)$, so active bit lengths decrease geometrically. Thus $s=O(L)$ and cumulative counts are $O(L)$. At each active start $w>Z$ we have $w=x/R+O(L)$ and $R\le4X/w$. With the cumulative counts fixed, each bad $w$ has $O(LR)$ possible starts $x$. Sum over bad values in each dyadic band by complete periods and over bands and counts, losing only $O(L^4)$ in the fraction. The first bad stage is therefore as rare as claimed. This proof works for all integer starts as well.

Consequences outside this exceptional set include the following.

* In any contiguous portion through the hit, $|b-2a|\le C_3\sqrt{LU}$ by summing over stages. If every intersected stage has $\ln w\le\eta L$ the bound becomes $C_3\sqrt{\eta L U}$ by geometric decay, with the same absolute constant.
* Every such portion has log ratio $\ge-C_4 U$. Indeed on a single stage (8) gives log ratio at least $\lambda b/2-O(\sqrt{bU})\ge-C_4 U/2$, after choosing $C_4$ large. Only the two end pieces can contribute negatively.
* On any prefix staying above $e^{\eta L}$ at each shortcut time, with fixed $\eta>0$, we can impose (8) **across the whole prefix** with constant $C_{2,\eta}$. Only boundedly many stages meet it, and subdividing intervals at their boundaries can only increase the total $E$ by Cauchy–Schwarz. The number of pieces increases by $O_\eta(1)$.

## 4. An upper bound on delayed starts

Work in (2), $I\le MT$. Apply Section 3 with $U=I$ and assume there is no hit by $H(L)$ physical steps. This includes the event $M_f(x)>Z$. Put
$$
 k=\left\lfloor\frac{H(L)\ln2-L+z-3}{\ln6}\right\rfloor,\qquad
 b_*=\lfloor H(L)\rfloor-k .
$$
We have $k\sim L/\lambda$, $2k-b_*=\Delta+O(1)$, and
$b_*\ln2-k\ln3\ge L-z+2$. If $B_k\ge b_*$, the $b_*$-th halving occurs by $H(L)$ with at most $k$ up steps. The first crossing of log ratio $L-z+2$ would be a record giving a value at most $2Z e^{-2}+O(L)<Z$. Hence $B_k<b_*$ and all values through the $k$th Syracuse iterate exceed $Z$.

Fix an arbitrarily small constant $\xi>0$. There is a prefix of $a$ Syracuse iterates, ending at a record ratio, with $b=B_a$ and
$$
 2a-b\ge(1-\xi)\Delta,\qquad a\le k,                            \tag{9}
$$
on which (8) holds across the whole prefix with a fixed constant $C_5$ depending on $\xi$.

To see this take $k_0=\lfloor(1-\eta)k\rfloor$ for $\eta>0$ small depending on $\xi$. Every shortcut prefix through the $k_0$th Syracuse iterate has log ratio at most $\lambda k_0+O(\sqrt{LI})=(1-\eta)L+o(L)$ by Section 3, so its value exceeds $e^{\eta L/2}$. At the $k_0$th Syracuse iterate the log ratio is also $(1-\eta)L+o(L)$ as a lower bound. Its value is at most $e^{2\eta L}$, since dropping the additive term changes the log of the trajectory by at most $O(L/Z)$ through the $k$th iterate. The stage containing this point starts at $w\le e^{4\eta L}$ because each stage value is at least $\sqrt w$. Thus the remaining interval through the $k$th iterate has $|b-2a|\ll\sqrt{\eta LI}$ by Section 3. Choose $\eta$ to make this at most $\xi\Delta/3$.

Take the largest ratio attained through the $k_0$th iterate. This occurs at the end of a Syracuse step since the successive halvings within a step only improve the ratio. From this record to $k_0$ the log ratio is nonpositive, hence $E(a',b')\gg b'$ for the counts of that interval if nonempty. By (8) on the high prefix it has $b'=O_\eta(I)=o(\Delta)$, and $a'\le b'$. The record therefore satisfies (9), and the full-prefix form of (8) holds as asserted.

### Splitting a record word into a few parts

Set $r=\lfloor L/I\rfloor$. Divide the record prefix into full blocks of $r$ Syracuse iterates in **forward** order, then one possible partial block. When testing a section for $V$ or admissibility, reverse it as in Section 2. For any fixed small $\beta>0$ we can partition the prefix into

* retained parts consisting of full blocks, each part admissible in reverse order.
* at most $\beta I/\ln L$ omitted parts, each with $V\le L^{C_0}$.

We can take $C_0$ sufficiently large in terms of $C_5$ **before** choosing $\beta$, and then take $D_0,K$ sufficiently large depending also on $\beta$. The retained runs outnumber the omitted ones by at most one. The omitted parts together satisfy
$$
 \sum_{\rm omitted} |b_i-2a_i|=o(\Delta).                       \tag{10}
$$

Here are the details. There are $O(I)$ full blocks. By (8), the number with $|b_i-2r|>D_0\sqrt{r\ln L}$ is at most $O(C_5 I/(D_0^2\ln L))$ for large $D_0$. Indeed each contributes $\gg D_0^2\ln L$ since $r\gg\ln L$, and one absorbs the $C_5 m\ln L$ term.

For any subword with $V>L^{C_0}$, one of the terms $\omega/3$ in $V$ has $\ln\omega\ge (C_0-2)\ln L$, since there are $O(L)$ terms. This corresponds to a shortcut interval **ending** at the end of the subword, with counts $a',b'$, where
$$
 a'\ln3-b'\ln2\ge(C_0-2)\ln L,\qquad
 b'\gg C_0\ln L,\qquad E(a',b')\gg b'.
$$
The latter two bounds use $a'\le b'$ and $a'/b'\ge\ln2/\ln3>1/2$. For $V>e^{0.01r}$ we likewise get $b'\gg r$. Applied to individual blocks these intervals are disjoint, so (8) bounds the number above $e^{0.01r}$ by $O_{C_5}(I/r)=o(I/\ln L)$, and the number above $L^{C_0}$ by $O_{C_5}(I/\ln L)$ for sufficiently large $C_0$.

Call a block boundary clean if $V$ on the **entire forward prefix** ending there is at most $L^{C_0}$. The final point is clean since it is a record, making every reversed prefix slope at most 1. There are still only $O_{C_5}(I/\ln L)$ unclean boundaries. For each use the terminal interval just found, and select disjoint ones greedily in decreasing order of length, dropping all that meet a selected one. A selected interval of length $b'$ accounts for at most $1+3b'/r$ original endpoints, since all endpoints of full blocks are spaced at least $r$ halvings apart. For the selected intervals (8) and the lower bounds on $E,b'$ give $\sum b'=O_{C_5}(I)$ after absorbing the term in $m\ln L$ by large $C_0$. This proves the boundary count.

Mark all disallowed blocks and the final partial block, if present. Also mark every maximal run of at least $K$ consecutive heavy blocks. The total number of marked blocks is $O_{C_5}(I/\ln L)$, and by choosing $D_0,K$ large enough the number of marked intervals is at most $\beta I/(2\ln L)$. Extend each such interval forward through the first clean boundary at or after its end. Merge any overlapping or adjacent marked intervals. The number of extra marked blocks is bounded by the number of unclean boundaries. Finally, in each remaining unmarked run move its trailing heavy blocks to the following marked interval, making a last marked interval if needed. There are fewer than $K$ such blocks per run. Merge again as necessary.

The retained runs now end on normal blocks and satisfy the required admissibility. The omitted runs end at clean boundaries, so each has $V\le L^{C_0}$ since the terms of a terminal section are among the positive terms of the full prefix offset. There are $O_{\beta,C_5,D_0,K}(I/\ln L)$ omitted individual blocks including the partial one, and the required bound on the number of omitted intervals holds for large $L$. In particular the omitted up count is $O(L/\ln L)=o(L)$. Their total $E$ is $O(I)$ by (8). Since $b_i\le4a_i+4E(a_i,b_i)$, the omitted halving count is $o(L)$ as well. Cauchy–Schwarz now gives (10).

### Counting the retained words

Use $t=-\lambda\Delta/(2L)$ in the retained parts and the fair law on the omitted parts. For a fixed ratio record as above, (9)–(10) give
$$
 \prod_{\rm retained}\frac{p_0(w_i)}{p_t(w_i)}
 =\exp\!\left(-t\sum_{\rm retained}(b_i-2a_i)
                   +\psi(t)\sum_{\rm retained}a_i\right)
 \le \exp(-(1-2\xi-o(1))I).
$$
Here $\sum a_i\le k\sim L/\lambda$ and $t=O(1/\sqrt r)$. These products concern whole retained parts. Their weights can be summed over all admissible strings once the displayed factor has been extracted.

At a fixed endpoint $y$, fixed total $a,b$, and fixed partition of the up indices, the count of possible starts is at most the number of compatible words. Each such word has fair probability $2^{-b}$. The transfer for retained parts has supremum operator norm at most $L^{C_0+4}$ by positivity and (5). For an omitted part, use the fair transfer of all words of that length with $V\le L^{C_0}$ and at most $20L$ halvings, as $b\le2k\sim2L/\lambda$ by (9). Its supremum norm on bounded functions is at most $L^{C_0+2}$ by positivity and (4) with $\ell=0$, summing over totals and using $\omega\le3V$. Thus for $p$ parts the count is at most
$$
 2^b 3^{-a}\exp(-(1-2\xi-o(1))I)\,L^{(C_0+4)p}.
$$
When bounding the product of operators we have dropped the total-count restriction, which is valid by nonnegativity.

Since $y=x3^a/2^b+O(L)>Z\gg L$, only $O(X3^a/2^b)$ endpoints occur. The counts and partition with $p$ parts have at most $(40L)^{p+3}$ descriptions by listing cut indices and types. Here $p\le 2\beta I/\ln L+1$. Take $\beta$ small enough after $C_0$ so these polynomial factors to the power $p$ together cost at most $\exp(2\xi I)$ for large $L$. As $\xi$ is arbitrary and the bad-stage probability was $O(e^{-10I})$, this proves the upper bound in the stated range.

## 5. A lower bound by counting inverse words

Choose $L$ at the minimizer for powers and $L=z^2$ for the logarithmic case, so $I\sim T$. Fix small $\xi>0$. Put
$$
 y_0=\exp(z+\xi\Delta),\qquad
 n_0=\frac{(H(L)+\xi\Delta)\ln2-L+\ln y_0}{\ln6}.
$$
These parameters leave a margin in both height and time. We choose a number $n$ of Syracuse steps with $n=n_0+o(\Delta)$, and set
$$
 b_0=\frac{L-\ln y_0+n\ln3}{\ln2},\qquad
 \Delta'=2n-b_0.
$$
Thus $n\sim L/\lambda$, $n+b_0=H(L)+\xi\Delta+o(\Delta)$ and $\Delta'=(1+O(\xi)+o(1))\Delta$.

For divisibility of block lengths set $r_0=L/I$, $d=2\lceil r_0^{1/4}/2\rceil$, $J=\lceil n_0/r_0\rceil$, $r=d\lfloor n_0/(Jd)\rfloor$ and $n=Jr$. This gives $r\sim r_0$ and $0\le n_0-n<Jd=o(\Delta)$ since $\Delta\asymp I\sqrt{r_0}$. Use $t=-\Delta'/(2n)$. We use (5) for this tilt and for changes of it of size $O(\xi/\sqrt r)$, with $C_1$ large enough for both and common choices of admissibility parameters. In this section $C_0$ is a sufficiently large absolute constant, and $D_0,K$ are chosen sufficiently large afterwards.

### Starting the transfer

We first show
$$
 \sum_{\substack{y_0\le y\le 3 y_0\\ y\ {\rm odd}}}
   \bigl[\mathcal A_{J_0}\rho_r\bigr] (y)\ \ge\ y_0 L^{-2}                  \tag{11}
$$
for large $L$. This is a short initial segment in *reverse* order. We use the fair coupling to find many compatible words of length $m=(J_0+1)r$ for this purpose.

Let $X'=y_0 2^{2m}/3^m$ and $L'=\ln X'=\ln y_0+\lambda m$. Take $x$ uniform odd in $[X',2X')$. Apply [the grid coupling](coupling.md) with scale $X'$ and even block size $d$. Its proof works unchanged for $(L')^\gamma\le d\le (L')^{1-\gamma}$ for any fixed small $\gamma>0$, since the number of blocks is polynomial, each individual comparison has arbitrary power accuracy in $d$, and the cutoff is $400d$. This condition holds for some $\gamma>0$ by (2) and $m\asymp r_0$. In particular $L'$ is bounded below by a fixed positive power of $L$. Also $d=o(z)$ since $L=z^2$ or $L\ll z^2$. Thus $d\mid m$ and on the iid event $S_m=2m$ with all $d$-block totals within $d/10$ of $2d$, the grid cutoff occurs after $m$ because the log scales decrease to $\ln y_0>400d$ through that time.

The event $S_m=2m$ has probability $\gg m^{-1/2}$ by the mass $\binom{2m-1}{m-1}2^{-2m}$ and Stirling. Enforcing the $d$-block bounds and $|b(w)-2r|\le D_0\sqrt{r\ln L}$ in each of the $J_0+1$ longer blocks costs $o(L^{-2})$ by exponential Markov for $D_0$ large. The coupling failure may also be taken $o(L^{-2})$. Thus the actual orbit matches these totals with probability $\gg m^{-1/2}$. All its values through this segment are above $\exp(300d)$ on this event by the height bounds in the coupling proof.

Use Section 3 additionally on this dyadic interval with barrier $\exp(200d)$ and parameter $U=\ln L$. It applies since $L'\le L$ for large $L$ and $\ln L=o(d)$. Removing $O(L^{-10})$ more probability makes every consecutive shortcut interval in the segment have log ratio at least $-C_4\ln L$. Consequently each $r$-block offset, and the full offset as well, are at most $L^{C_0}$ by summing at most $m$ reversed slopes, choosing $C_0>C_4+2$. The constants here precede the choice of $D_0,K,J_0$. The terminal value belongs to $[y_0,3y_0]$, since the linear part belongs to $[y_0,2y_0)$ and $L^{C_0}=o(y_0)$.

All these words have normal blocks in reverse order. With fixed $m$ and terminal $y$ each backward word recovers at most one $x$. Its weight in the transfer on the left of (11) is $3^m 2^{-2m}\exp(-m\psi(t))\gg 3^m2^{-2m}$ since $m t^2=O_{J_0}(1)$. Summing over the $\gg X'/\sqrt m$ starts proves (11).

### Extension and the physical deadline

By (5), replacing $\mathcal A_{J_0}\rho_r$ by $\mathcal A_J1$ in (11) costs $O(y_0 L^{-10})$. We may further require the total $b=b(w)$ to satisfy
$$
 |b-b_0|\le \xi\Delta/100.                                    \tag{12}
$$
Indeed the $p_t$ mean of $b$ is $n(2+\psi'(t))=b_0+O(I)$. On the upper tail, compare the $p_t$ weight with the $p_{t+s}$ weight for $s=c_6\xi\Delta/n$ and a sufficiently small $c_6>0$. Their ratio is
$$
 \exp\{-s(b-2n)+n(\psi(t+s)-\psi(t))\}
 \le \exp(-c_7\xi^2 I)
$$
for some $c_7>0$ by Taylor expansion and $I=o(\Delta)$. Use negative $s$ for the lower tail. The supremum bound in (5) at the shifted tilts makes this cost $o(y_0 L^{-10})$ since $\ln L=o(I)$. The admissible sets are the same at all these tilts.

By pigeonholing choose a **single** $b$ in (12) such that the sum of $3^n p_t(w)$ over the remaining compatible pairs $(y,w)$ is at least $y_0 L^{-4}$. On these words
$$
 \frac{p_0(w)}{p_t(w)}=\exp(-t(b-2n)+n\psi(t))
 \ge \exp(-(1+O(\xi)+o(1))I),
$$
using $\Delta'^2/(4n)=(1+O(\xi)+o(1))I$. Since $p_0(w)=2^{-b}$, we obtain at least
$$
 y_0\, 2^b 3^{-n} L^{-4} \exp(-(1+O(\xi)+o(1))I)                \tag{13}
$$
pairs. These pairs give distinct positive odd starts, as forward motion for a fixed number $n$ of Syracuse steps uniquely recovers both the exponents and the endpoint.

For **arbitrarily many** admissible blocks the full real offset is at most $2L^{C_0}$ by the geometric argument before (6). Each nonempty reverse prefix has offset at most this and slope at most three times its offset. Therefore every backward Syracuse state is at least $(y_0-2L^{C_0})/(6L^{C_0})>Z$. In forward motion the intermediate values between odd states also exceed $Z$, since the only intervening steps after an up are halvings.

The recovered starts $x$ satisfy
$$
 x\le 3y_0\,2^b 3^{-n},\qquad
 \ln x\le L+(\ln2)\xi\Delta/100+\ln3.
$$
Their physical trajectory has been checked through $n+b\ge H(L)+0.98\xi\Delta$ for large $L$. This is beyond $H(\ln x)$ because $H'(L)=c+o(1)<12$ for large $L$. Taking $N=\lceil 3y_0\,2^b3^{-n}\rceil$ and using (13), then letting $\xi$ tend to zero, gives $D_f(Z)\ge \exp(-(1+o(1))T)$.

## 6. Completing the uniform upper bound

Take first $2X>Z$, $L\le\exp T$. In Section 3 choose $U=T$, which satisfies $U=o(z)$ and $U\ge\ln L$. Outside probability $O(e^{-10T})$, a first hit occurs and its log ratio is at most $L-z/2+O(1)$. Indeed, as in the timed proof, the stage of the hit starts at $w>Z$ with cumulative ratio at most $2x/w$ and has gain at most $\sqrt w$. The physical cost is therefore at most
$$
 cL-cz/2+O(\sqrt{LT})
$$
by the first consequence of (8) and the identity
$a+b=c(b\ln2-a\ln3)+(1+c\ln3)(a-b/2)$. When $I>MT$ with $M$ a sufficiently large fixed constant, the combined slack $cz/2+\epsilon\sqrt L f(L)$ exceeds twice the error. This follows directly from the formula for $I$. In particular the cost bound is then at most $cL-cz/4+\epsilon\sqrt L f(L)/2$. This treats the remaining dyadic scales up to $\exp T$ in logarithmic size.

For $L>\exp T$ use [the resampling recursion with the adjusted budget](timed.md#upper-tails-on-all-scales). The replacement logarithm is between $0.9L$ and $0.999L$, and the comparison errors sum to $O(e^{-5T})$ by using exponent 5. At entry to $[0.9\exp T,\exp T]$ one has $I/T\to\infty$ uniformly. The preceding direct bound allows both the required lower cutoff on the index of the visit and the conversion to an odd hit. Indeed, through the first $2\lfloor0.015L\rfloor$ Syracuse iterates, at most $0.2L$ halvings occur except with probability $O(L^{-5})$, so an earlier hit would be impossible there. The spare half of the tolerance absorbs the additional $\log_2 Z$ halvings if needed. This gives probability $O(e^{-5T})$ for a delayed start at any of these larger scales.

Below $2X\le Z$ there is nothing to prove. Thus the upper bound $\exp(-(1-o(1))T)$ holds on every odd dyadic interval, uniformly. Sum over dyadic intervals and initial powers of two as in [the resampling proof](resampling.md). This proves (1).

## Perspective and dependencies

The transfer estimate was motivated by prior localization and residue-count arguments, in particular [rStation 9](https://rstation.ai/problems/collatz/papers/9) and the presentation of the selected-block construction in [rStation 10, §4](https://rstation.ai/problems/collatz/papers/10). The use of a long run of large real offsets as the rejected event lets us iterate at a single block size where the likelihood change still has bounded second moment. All the kernel estimates needed here were proved above.

For comparisons see also [rStation 191](https://rstation.ai/problems/collatz/papers/191), which treats translated relative thresholds, and [rStation 424](https://rstation.ai/problems/collatz/papers/424). Earlier moderate deviations are attributed to Leen in the literature. We have not identified the exact overlap with all his manuscripts. The comparison concerns attribution and does not supply an input to the proof. We make no priority claim. No formal verification is claimed.
