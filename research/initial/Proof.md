# A subquadratic bound in the bit length for relaxed Collatz paths

Research draft, 26 December 2026

**Results.** Let $\tau(n)$ be the shortest length of a path to 1 when $3x+1$ is always allowed and halving is allowed on even inputs. Subject to Proposition 1.2 of [On the Relaxed Collatz Conjecture](https://github.com/Leeham06972452/relaxed-collatz-conjecture/blob/c647b37ea852839c70535d32f80eba1755bf1cbe/paper.tex), I obtain the following bounds, counting **all** steps.

* For every sufficiently large $n$, writing $L=\log_2 n$, I get $\tau(n)=O(L^2/\log\log L)$. The basic construction gives $O(L^2)$ in Section 3. Section 4 gives a short argument for $o(L^2)$, and Section 6 gives the explicit saving.
* For a set of natural density one, $\tau(n)\le6\ln n$. Section 7 estimates the number of exceptions.
* Section 8 gives a necessary condition for a uniform logarithmic bound. It uses no computer checks or external results.

**I have not proved $O(\log n)$ for all $n$.** The bottleneck is ruling out many expensive decreases in succession. An individual decrease can require logarithmically many steps.

This is a computer-assisted argument. The accompanying source archive contains the verification scripts and uses external window data. The supplied checks test the additional finite lemmas. They do not verify the cited proposition or the rest of this argument in a proof assistant.

## 1. Coordinates and a lifting rule

Use $U(x)=3x+1$ and $D(x)=x/2$, the latter only on even integers. Write $x\to y$ for a finite legal path. A word with $a$ upward steps and $b$ halvings has the form

$$
y=\frac{3^a x+c}{2^b}=\frac{x+C}{R},\qquad
R=2^b/3^a,\quad C=c/3^a.
$$

Thus $R>1$ means a contracting linear part. Concatenation has the rule
$(R,C)(s,E)=(Rs,C+RE)$. Let $h(i)=\lceil i\log_2 3\rceil$.

We use the cited proposition in this form. For positive $x,y$, $3\nmid y$, $a\ge2$, $b\ge0$ and $R\ge133/200$, a word with these counts exists whenever $C=Ry-x\in I_x$, where $I_x=1/2+W_x$ is given by the paper's table indexed by $x\bmod128$. We also use its qualitative corollary that every fixed positive integer can reach 1.

For a legal prefix with counts $p,q$ and integer offset $c_0$, ending at $z$, the sufficient test becomes

$$
 C\in (c_0+2^q I_z)/3^p,\qquad R\ge (133/200)2^q/3^p,
 \quad a\ge p+2,\quad b\ge q. \tag{1}
$$

A signed word, tested at an integer $v$ which may be negative, works unchanged at $v+2^b t$ and translates the output by $3^a t$ for integer $t$. This follows by tracking the translation at each step. We can also use the paper's criterion at negative endpoints by translating both endpoints in this fashion with $t$ a sufficiently large multiple of 128. This preserves the row, offset and target coprimality when $a\ge2$. Translate the resulting word back. The actual paths used on positive inputs always stay positive.

## 2. Four finite facts

All integer congruences involving powers of two and a rational with odd denominator use its ordinary modular interpretation. Constants are deliberately conservative.

**A. Local alternative.** Every positive $y$ either

* admits a word of at most 80 upward steps and 115 halvings with $s>1$ and $0\le E\le3(s-1)$, or
* has a rational $e=J/3^i\in[1,5/2]$, with $h(i)+26\le115$, such that $2^{h(i)+26}\mid 3^i y+J$.

The possibilities in the second case form a fixed finite list. Call such a record a shadow.

**B. Starting at a shadow.** For every shadow emitted by the check of A, with $x=y$ and $d=e$, there is a path

$$
 x\longrightarrow (x+d)/R-1,
 \quad .151\le R\le2,\quad a\ge\max(12,i+1),\quad 10\le b\le h(i)+26
 \tag{2}
$$

for large $x$. The counts here are bounded by an absolute constant. The target is an integer congruent to $-1$ modulo 3. Its positivity is the only reason for the large-$x$ qualification.

**C. Loops.** For every $k\ge0$ there is a signed path $-1\to-1$ with exactly $k$ halvings and ratio $s\ge .026$. Necessarily $s\le1$ since the normalized offset is $1-s\ge0$. Hence its length is $O(k+1)$.

For $k<16$ search words with at most $k$ upward steps. Otherwise put $u=2^k/3^{\lfloor k/\log_2 3\rfloor}\in[1,3)$. For $j=1,2$, test $s=u/3^j$ and $C=1-s$ by (1) using prefixes from $-1$ with $p,q\le9$. The closed intervals of $u$ so obtained with $1/8\le s\le1/2$ cover $[1,3]$. The total upward count is at least 11, so at least two remain.

**D. Replacing the current path.** Suppose the original $x$ is sufficiently large and $x\equiv3\pmod4$. Let

$$
 i\ge12,\qquad 1\le d\le8,\qquad
 3^i(x+d)\in 2^{h(i)+19}\mathbb Z. \tag{3}
$$

Then one can choose $1\le a\le24$, $0\le b\le19$ and a positive odd $m\le63$ coprime to 3 so that, with

$$
 R=2^{h(i)+b}/3^{i+a},
 \qquad x\longrightarrow z=(x+d)/R-m,
$$

the displayed path has exactly $i+a$ upward steps and $h(i)+b$ halvings. In addition, one of the following holds.

* $m=1$, $d\le5/2$, and $.151\le R<1.001$.
* A signed suffix starting at $-m$ with at most $19-b$ halvings and bounded upward count gives total ratio $R_f\ge1.001$, including the main path. An empty suffix is allowed.

Indeed $z$ is integral, $z\equiv-m\pmod 3$, and $z+m$ is divisible by $2^{19-b}$. This allows the signed suffix to be lifted to $z$. It ends at $(x+d)/R_f-v$ for some positive integer $v$, because negative inputs stay negative. Thus the total normalized offset is at most $d$.

The main finite covering in D is independent of $i$. Put $t=2^{h(i)}/3^i\in[1,2)$, so $R=t2^b/3^a$. For fixed $x$ residue, $a,b,m$, (1) gives intervals for $d-mR$. The check covers the full rectangle $1\le t\le2$, $1\le d\le8$. See Section 5 for implementation details.

## 3. A constant-factor decrease in logarithmically many steps

Apply A at the original $x$. A local descent gives $y-3\le(x-3)/s$ with $s>1$ from a finite set, enough for uniform contraction at large $x$. Even $x$ and $x\equiv1\pmod4$ also have the immediate choices $D$ and $UDD$, respectively. We may therefore suppose $x\equiv3\pmod4$ and start with B.

We now have a path to $y=(x+d)/R-1$ with $1\le d\le5/2$, $.151\le R\le2$. If $R\ge1.001$ we are done. Otherwise put $k=v_2(y+1)$ and $y+1=2^k t_0$ with $t_0$ odd. Apply C by translation. The output is $3^j t_0-1$ for some $j$, and is even. Halve once more. The cumulative word from $x$ now has

$$
 r_0=2Rs\ge 2(.151)(.026)>1/128,\qquad C_0=d-r_0/2.
$$

As long as the cumulative ratio $r<1.001$, apply A at the current endpoint. Append the local descent whenever returned. Only a bounded number can be appended as each multiplies $r$ by a factor uniformly greater than 1. For the current offset $C$, the concatenation rule gives

$$
 d-r_0/2\le C\le d-r_0/2+3(r-r_0).
$$

If $r\ge1.001$ we are done. Otherwise A gives a new shadow $e=J/3^j$ at the current endpoint $Y=(x+C)/r$. Write $r=2^B/3^A$ and put

$$
 d'=C+r e,\qquad i'=A+j.
$$

The key estimates are

$$
 d'\ge d+r_0/2\ge d+1/256,
 \qquad
 d'\le d+5.5r-3.5r_0 < 2.5+5.5(1.001)-3.5/128 <8.
$$

Also $i'\ge12$ and

$$
 3^{i'}(x+d')=2^B(3^jY+J)
 \in 2^{B+h(j)+26}\mathbb Z
 \subseteq 2^{h(i')+19}\mathbb Z.
$$

Here $B\ge h(A)-7$ follows from $r\ge1/128$, and $h$ is subadditive. Thus D applies to $i',d'$.

**Discard** the earlier path from $x$ and use D directly from $x$. Either it gives contraction, or we are back at (2)'s type of endpoint with a strictly larger $d$ still at most $5/2$. There can be at most 384 such increases. The only unbounded count added between replacements is the loop of C, where $k\le\log_2((x+d)/R)=O(\log x)$. The new upward count in D is the previous count plus a bounded amount. Consequently the final word costs $O(\log x)$ steps.

Every successful branch gives uniform contraction for sufficiently large $x$. In the branches ending with $r\ge1.001$ the offset divided by $r$ is bounded, by the displayed estimates or the signed suffix formula. Thus for absolute $\theta<1$ and $x_0$, each $x\ge x_0$ reaches an integer at most $\theta x$. The finitely many smaller inputs can use the qualitative result. This proves $O((\log n)^2)$.

## 4. A little-o improvement

The words in Section 3 have an additional property. For any **fixed** number $l$ of successive constant-factor decreases starting at $x$, write the combined word as

$$
 (2^B/3^A)Y=x+C.
$$

Then $A+B=O_l(\log x)$ and $C$ has a representation

$$
 C=\sum_{j=1}^s c_j u_j,\qquad u_j=2^{b_j}/3^{a_j}, \qquad
 s=O_l(1),\quad a_j+b_j=O_l(\log x),\quad 0<u_j=O_l(1), \tag{4}
$$

where the $c_j$ range over a fixed finite set of rationals depending on $l$. To see this, the first $d$ is from a finite list. After a loop and its extra halving followed by local words with combined data $(s_1,E_1)$, the new shadow is

$$
 d'=d+r_0(E_1+s_1e-1/2).
$$

The bracket is from a finite list. The factor $r_0$ is bounded with exponents of logarithmic size. If these local words finish the decrease instead, the offset is $d+r_0(E_1-1/2)$. A successful signed suffix gives $d-R_f v$ with $v$ from a finite list. Direct local decreases and initial successes satisfy (4) too. The number of replacements is absolutely bounded, and concatenating $l$ decreases multiplies their offsets by products of bounded ratios. This proves (4), even though the intermediate words may be long.

**Claim.** For every fixed $l$, the total number of halvings in these decreases satisfies $B\le(1+o_l(1))\log_2 x$.

Suppose instead that $B\ge(1+\eta)\log_2 x$ on a sequence with $x\to\infty$ for some fixed $\eta>0$. Pass to a subsequence with fixed $s$ and coefficients in (4). Among such descriptions on infinite subsequences with fixed rational coefficients choose one with minimal $s$, allowing rational recombinations. The case $s=0$ is impossible since $2^B\mid x$.

Apply the $S$-integer version of the Subspace Theorem with $S=\{\infty,2,3\}$ to the rational vector $(x,u_1,\ldots,u_s)$. Use the coordinate forms at infinity and 3. At 2 replace the first coordinate form with $X_0+\sum c_jX_j$. The forms at each place are independent. Since $|u_j|_\infty|u_j|_2|u_j|_3=1$, the product of the absolute values of these forms is

$$
 x |x|_3 |x+C|_2 \le x 2^{-B} \le x^{-\eta}.
$$

Here $Y$ is a positive integer. The multiplicative height of the vector is at most $x^{O_l(1)}$ by (4), so the theorem applies with a fixed positive exponent. Some proper rational subspace contains infinitely many of these vectors. A fixed linear relation on that subsequence cannot involve $x$ with nonzero coefficient because $x$ tends to infinity and each $u_j$ is bounded in the real absolute value. A relation among the $u_j$ eliminates a term of (4), contradicting minimality.

This proves the claim. See [Y. Bilu, The many faces of the Subspace Theorem, Theorem 2.3'](https://smf.emath.fr/sites/default/files/2024-10/AST317__sample.pdf) for the formulation used here.

Each decrease has final ratio greater than 1, so $A\le B/\log_2 3$. There are at most $K\log n+O(1)$ decreases for a constant $K$ independent of $l$. Grouping them into blocks of $l$ and using, for example, $B\le2\log_2 x$ for sufficiently large $x$ gives a limsup for total steps divided by $(\log n)^2$ bounded by an absolute constant times $1/l$. For each fixed $l$ the remaining bounded-size inputs and the last incomplete block have negligible cost. Now let $l$ tend to infinity.

### What remains for a logarithmic bound

The threshold in the claim depends on $l$. Choosing $l$ proportional to $\log n$ is unjustified. A sufficient next step is a uniform bound $B=O(\log x+l)$ for the sparse sums arising from these particular paths, with an absolute constant. The fixed-dimensional Subspace Theorem does not supply this.

## 5. Reproducing the finite checks

From the extracted directory run `sh run.sh` with GNU C++17 and Python 3.10 or newer. No Python packages are required. Run in a fresh directory as the script generates local files named `emit`, `check` `hits` and `average`. The checks use the [original windows](https://github.com/Leeham06972452/relaxed-collatz-conjecture/blob/c647b37ea852839c70535d32f80eba1755bf1cbe/windows.txt), Git blob `2ed42582c2e1` (abbreviated). This assumes the paper's result for those windows. It does not need the large finite covering from the original proof at runtime.

* **A.** The program `emit.cpp` lifts live residue classes one bit at a time. At depth $b-1$ it stores attainable pairs $(a,c)$ with exactly $b-1$ halvings. On a lift to $b$ bits the next parity is known. If odd, $U$ replaces $c$ by $3c+2^{b-1}$. On an even state one may use any even number of upward steps before the next halving, each pair replacing $c$ by $9c+2^{b+1}$. A halving increments the denominator exponent only. An attained $2^b>3^a$, $c\le3(2^b-3^a)$ closes the entire residue. Alternatively the program tests $J=3^i+(-3^i(x+1)\bmod 2^b)$ when $b=h(i)+26$. If $J\le(5/2)3^i$ it emits the shadow. Search pruning only discards candidate paths, never an unresolved residue. Unsigned wraparound on expressions involving $x$ only occurs where the low bits are used. There were no live residues after 115 bits.
* **B.** The script `initial.py` checks (1) for every emitted record using at most two steps of each type as prefix. All 3,259 records passed.
* **C.** The function `loops` in `verify.py` checks the finite cases and the interval union with rational arithmetic.
* **D.** The same script generates legal prefixes with at most 11 upward steps and at most $k-7$ halvings for a residue modulo $2^k$. This leaves the seven bits needed for the window. For each lower bound on $R$ it merges usable intervals from (1). Separately, for each candidate $m$ it searches signed suffixes by following the magnitudes $z\mapsto3z-1$ and $z\mapsto z/2$ when even. The gain recorded is achieved using at most $\min(16,19-b)$ halvings. All the counts are bounded. The case $m=1$ can use the empty suffix. In D the total upward count is at least 13, as required for (1).
* For a phase interval $t\in[t_0,t_1]$, `check.cpp` bounds $R$ by $[v,V]$. If $[L,H]$ is an interval of usable offsets at lower ratio $v$, then every $d\in[L+mV,H+mv]$ works throughout the phase interval. The code only uses sufficient lower bounds for the signed gain and caps the interval at $5/2$ when relying on the first outcome in D. It sweeps the union from 1 to 8, bisecting the phase if necessary. The fixed-point grid is $10^{-9}$, with usable intervals rounded inward and uncertainty rounded outward. Products for the ratio endpoints use 128-bit temporaries. If unresolved, the input residue is split into its two lifts. The counts of residues tested at depths 7 through 14 were 32, 64, 36, 32, 34, 18, 28 and 26. No unresolved residue remained.


## 6. An explicit improvement by determinants

Here is a separate, elementary argument for the asymptotic bound

$$
 O\!\left(\frac{L^2}{\log\log L}\right),\qquad L=\log_2 n.
$$

The saving is a triple logarithm in $n$. This section is independent of Section 4's application of the Subspace Theorem. It is the most tentative part of the argument.

### 6.1. Many expensive blocks would give a low-rank matrix

Take $m=\lfloor c\log\log L\rfloor$ consecutive decreases per block, for a sufficiently small fixed $c>0$. Use disjoint blocks and set aside the incomplete last one. There is an absolute constant $K$ so that each full block satisfies

$$
 x+\sum_{j=1}^{s} c_j u_j=(2^B/3^A)Y,
 \quad u_j=2^{b_j}/3^{a_j},\quad s\le K m,
 \quad |b_j-a_j\log_2 3|\le K m,\quad 0\le a_j,b_j\le K m L.
$$

Indeed (4) can be concatenated using the same finite coefficient set for each decrease, multiplying the units by all preceding ratios in this block. Every ratio introduced lies between two fixed positive constants before concatenation. The starts $x$ decrease by at least a fixed factor between successive blocks. We only consider the part above a fixed large threshold.

Call a block expensive if $B\ge 3L$. We show there are fewer than $L/M^2$ expensive blocks, where $M=\lceil K m\rceil$, for all sufficiently large $L$. Otherwise select such blocks and first fix $s$ and the coefficient list by pigeonholing. Partition the rows further by placing each $b_j$ in bins of width $H=L/(100M)$. The loss in row count is at most $\exp(O(M\log M))$ including the earlier pigeonholing. In any cell the column $u_j$ divided by a fixed entry of that column has real size $2^{O(M)}$, and all its entries have a common denominator dividing

$$
 2^{\lceil H\rceil}3^{\lceil(H+2M)/\log_2 3\rceil}.
$$

This follows by bounding the variation of each exponent separately. Select a largest cell. It contains $r\ge L^{2/3}$ rows for large $L$.

The column of starts $x$ belongs to the real span of the unit columns. If not, choose an independent basis of the latter, normalize each basis column as above, and take a nonzero square minor including $x$ of size $g+1\le M+1$. Its real absolute value is at most $2^{L+O(M^2)}$. In this minor replace $x$ by the column $2^B Y/3^A$ without changing the determinant, using the displayed identity and column operations. This shows its 2-adic valuation is at least $3L-g\lceil H\rceil$. From the original minor, its denominator away from 2 divides $3^{g\lceil(H+2M)/\log_2 3\rceil}$. A nonzero rational with these properties has real absolute value at least $2^{3L-2gH-O(M^2)}$, a contradiction.

### 6.2. Reducing the number of columns

We now have $x=\sum_{j=1}^g \lambda_j u_j$ on $r$ rows, with $1\le g\le M$. Here we use the original, unnormalized units. Each row's $x$ is positive. Successive starts, even after selecting a subset of rows, decrease by a factor at most some $\theta<1$. We will reduce $g$ until a contradiction, using only these properties and the stated bounds on the exponents.

Let $P=\max_j |\lambda_j|$, attained at $j_0$. On the half of the rows with smallest $x$ we have $x\le P2^{-\gamma r}$ for some absolute $\gamma>0$, since the largest $x$ is at most $M2^M P$ and the starts decay geometrically. All estimates below require only $r\ge L^{1/2}$, which we check at the end.

For each retained row choose a subset $T$ of minimum cardinality containing $j_0$ such that, writing $k=|T|$,

$$
 \left|\sum_{j\in T}\lambda_j u_j\right|\le P2^{-D_k},
 \qquad D_k=\gamma r/2^{g-k}.
$$

The full set works. A singleton cannot work since $u_{j_0}\ge2^{-M}$ and $D_1\gg M$. Fix $T$ by pigeonholing, losing a factor at most $2^M$. Bin the $k$ exponents $b_j$ for $j\in T$ at width $h=D_k/(100k)$, losing another factor at most $(C ML/h)^k$ for a fixed $C$.

On this cell we can restrict to a subset of rows so that the $k$ columns fall into proportional groups with linearly independent representatives. We need control over the number of rows retained. Start with singleton groups. Whenever representatives have a linear dependence, use one with rational coefficients and omit zero coefficients. On every row the least 2-adic valuation in this dependence must occur at least twice. Pigeonhole a pair attaining the minimum. This fixes the difference of their $b_j$'s, hence leaves only $O(M)$ options for their $a_j$ difference by the real size bounds. Restricting to one option makes the pair proportional on all retained rows. Merge their groups and repeat. This costs a factor at most $(C M^3)^k$ in rows.

In fact there can be only **one** group. Normalize each representative column by its value in a fixed retained row. Select a nonsingular square minor of the representatives. As in Section 6.1 its nonzero determinant has magnitude at least $2^{-2kh-O(kM)}$, by the common denominators. Each cofactor has magnitude at most $2^{O(M^2)}$. On all rows the sum over $T$ is bounded by $P2^{-D_k}$. Solving with this minor bounds the contribution of each group separately on every retained row by

$$
 P2^{-D_k+2kh+O(M^2)}\le P2^{-D_k/2}.
$$

If the group containing $j_0$ were a proper subset, this would contradict minimality on each retained row, since $D_{k-1}=D_k/2$. Thus $k$ columns can be replaced by a single representative with a new coefficient. The remaining representation of $x$ now has at most $g-k+1$ columns.

### 6.3. Accounting

Write $F=\log(L/r)$, enlarging $L$ by a constant factor inside this logarithm if necessary to make $F$ nonnegative. For one reduction, the losses above imply

$$
 F_{\rm new}\le (k+1)F+O(M^2).
$$

Initially $F=O(M\log M)$ by the assumption of at least $L/M^2$ expensive blocks and the losses in Section 6.1.

Since $k\ge2$ and each reduction removes at least $k-1$ columns, the product of the factors $k+1$ is at most $3^M$. Thus throughout, $F=O(3^M M^3)=o(\log L)$ for sufficiently small $c$. This justifies $r\ge L^{1/2}$ at every stage. The impossible singleton case ends the argument. Consequently there are fewer than $L/M^2$ expensive blocks.

Each expensive block costs $O(mL)$, the others cost $O(L)$ each since $A\le B/\log_2 3$, and there are $O(L/m)$ blocks overall. The incomplete block costs $O(mL)$. This proves the asserted bound.

## 7. A logarithmic bound for almost every start

Write $\tau(x)$ for the minimum total path length. For some absolute $c>0$, I get

$$
 \#\{n\le N:\tau(n)>6\ln n\}
   =O\left(N\exp(-c\sqrt{\ln N})\right).
$$

In fact one may replace 6 by any constant strictly above the ratio in (5) below. The constant 6 uses natural logarithms.

Fix $k=27$. For each residue modulo $2^k$ choose a word with exactly $k$ halvings ending in a halving that minimizes the number of upward steps. Use a fixed tie break. There are at most $k$ upward steps since ordinary Collatz offers this many or fewer. The choice is valid throughout the residue class by translation.

The exact sum of the minimum upward counts over the $2^{27}$ residues is $1,505,326,150$. This is checked in `average.cpp`: at even input $2x$ the candidates for the value after the first halving are $x,9x+2,9(9x+2)+2,\ldots$ at upward costs $0,2,4,\ldots$. At odd input one $U$ is compulsory. Stop testing once the upward cost alone reaches the current best.

With $\mu=1505326150/(27\cdot2^{27})$ the mean number of upward steps per halving in this experiment satisfies

$$
 \frac{1+\mu}{\ln 2-\mu\ln3}=5.9773\ldots < 6. \tag{5}
$$

Choose $p>\mu$ close enough that the same strict inequality holds for $p$, and write $d=\ln2-p\ln3>0$.

For uniform input modulo $2^{kh}$ the $h$ successive block costs are independent and identically distributed. Conditional on the low $k$ bits, the high part $t$ changes the block output by $3^a t$ for fixed $a$, an invertible multiplication modulo $2^{k(h-1)}$. Thus each block leaves a fresh uniform residue. The probability that the sum of the upward costs exceeds $pkh$ is at most $\exp(-c_1 h)$ by Hoeffding's inequality for bounded independent variables.

Use the following rule at the start of a stage, at value $y\in[2^s,2^{s+1})$. Set $h=\lfloor s/(2k)\rfloor$. Call $y$ bad if the indicated $h$ blocks use more than $pkh$ upward steps. The dyadic interval contains entire residue periods, so at most $O(2^s e^{-c_2s})$ starts there are bad. On good inputs, stop at the **first block boundary** where the stage ratio has $\ln R\ge khd$. Such a boundary exists by the cost test. If $b\le kh$ halvings have been used then $a\ln3=b\ln2-\ln R\le pkh\ln3$. Thus the stage uses at most $((1+p)/d)\ln R$ total steps.

There is a subtlety here. A later stage does not necessarily begin at a uniformly distributed integer. To handle this, take $N\le n<2N$, and stop using these stages once $s<\sqrt{\ln N}$ or the first bad start is met. At each completed stage boundary let $R_*$ be the cumulative ratio. Every earlier prefix ratio is at most $2^k R_*$: earlier block boundaries within a stage are below its stopping threshold, every stage ends at a record among block boundaries, and a partial block increases the ratio by at most $2^k$.

The cumulative normalized offset is the sum of the prefix ratios immediately before each $U$, divided by 3. Consequently the current value satisfies

$$
 y=n/R_*+O(\ln R_*).
$$

This uses the telescoping cost bound from the completed stages. At boundaries still above the cutoff, $\ln R_*=O(\ln N)$ and $R_*\le4N/y$ for sufficiently large $N$. Indeed if $R_*$ first crosses $4N$, its logarithm is still $O(\ln N)$ at that crossing, since the preceding value was $O(N)$ and the last stage used at most $s/2$ halvings. Then $y=O(\ln N)$, below the cutoff. Below $4N$ the displayed estimate gives the sharper bound since $y\gg\ln N$.

For each possible bad $y$ above the cutoff and each pair of cumulative counts there are therefore $O((N/y)\ln N)$ possible starting integers $n$, by that same estimate. There are $O((\ln N)^2)$ pairs. Summing over bad $y$ in the dyadic intervals gives at most

$$
 O\left(N(\ln N)^3 \sum_{s\ge \sqrt{\ln N}} e^{-c_2s}\right)
$$

exceptional starts. On all others the completed stages cost at most $((1+p)/d)\ln n+O(1)$. For this last statement note that at the first boundary below the cutoff, $R_*\le 4N$ as well: the preceding ratio was at most $4N/y_{\rm prev}$ and the final stage can multiply it by at most $\sqrt{y_{\rm prev}}$. The remaining value has logarithm $O(\sqrt{\ln N})$, so Section 4 or Section 6 finishes it in $o(\ln N)$ steps. This proves the bound on $[N,2N)$, and summing dyadic ranges gives the stated result.

## 8. A lower bound every proposed logarithmic proof must satisfy

This observation is independent of the paper and of all finite checks. Starting with an odd $X_0=n>1$, repeat until $X_j=1$:

$$
 k_i=v_2(X_i+1),\qquad
 p_i=\left\lfloor\frac{k_i-1}{\log_2 3}\right\rfloor,\qquad
 X_{i+1}=3^{p_i}\frac{X_i+1}{2^{k_i}} .
$$

Each new value is odd and at most $(X_i+1)/2$. **Every relaxed path to 1 must use more than $\sum_{i<j}k_i$ halvings.** This is not a prescription for which path to take.

Let $B_i,A_i$ be the cumulative sums of $k,p$ before step $i$, $R_i=2^{B_i}/3^{A_i}$ and $d_i=R_i X_i-n$. Then $d_0=0$, $d_{i+1}=d_i+R_i$ and $R_{i+1}\ge2R_i$, so $d_i<R_i$. Also $X_{j-1}\ge3$ gives $n\ge3R_{j-1}-d_{j-1}>d_j$.

At the start, the actual input is one below the integer $X_0+1$. For the first $B_1$ halvings compare the path with the image of $X_0+1$ under the same steps with the $+1$ omitted from $U$. The comparison value remains integral and strictly above the actual value. Indeed $U$ takes a gap of at least 1 to a gap of at least 2, and halving preserves strict inequality when both outputs are integral.

In general, for the stretch from halving $B_i$ to $B_{i+1}$, use comparison value

$$
 (n+d_{i+1})3^a/2^b=3^{a-A_i}2^{B_i-b}(X_i+1)
$$

at cumulative counts $(a,b)$. At the switch the comparison value increases. It stays integral as long as $a\ge A_i$ and $b\le B_{i+1}$. The first condition holds initially for $i=0$. At halving $B_{i+1}$ the integral gap is at least 1 and at most $d_{i+1}3^a/2^{B_{i+1}}$. Hence $2^{B_{i+1}}/3^a\le d_{i+1}<R_{i+1}$, which implies $a>A_{i+1}$ as required for the next stretch.

At every such prefix, $2^b/3^a\le d_{i+1}<n$, so the actual value is strictly above 1. The same holds at $B_j$, and further upward steps cannot reach 1. This proves the lower bound.

For example, $n=2^{20}-1$ gives $\sum_i k_i=51$, hence at least 52 forced halvings. To prove a uniform logarithmic upper bound, one would have to show, at least implicitly, that the sum in this decreasing auxiliary recurrence is $O(\log n)$. I do not know whether controlling it alone would suffice.
