# Normal digit strings with asymptotically zero optimal gain

Use $h_{2,k}$ and $h_{3,k}$ as in [entropy.md](entropy.md).
The input is a $p$-adic digit string and the word legality tests
are the finite ones on its prefixes. Normality in base $p$ means
that each specified adjacent string of $l$ digits has limiting
frequency $p^{-l}$, with digits read from the low end and overlaps
counted. Equivalently the real number whose fractional digits are
the input digits in that order is normal to base $p$.

**Theorem.** For each $p=2,3$ any finite digit prefix (a unit
if $p=3$) extends to uncountably many such normal inputs on which
$$
                          h_{p,k}=o(k).
$$
One such extension can be computed by a single algorithm given
the prefix. In particular on the binary examples even the best relaxed word
through $k$ halvings needs $k/\log_2 3+o(k)$ upward steps.
In the reverse problem the ternary examples need
$(\log_2 3)k+o(k)$ doublings through $k$ inverse ups.

Normality alone therefore cannot replace the unbiased-input
hypothesis for these finite optimization problems. The result
concerns infinite digit strings. It does not contradict the
density or almost sure conclusions in the unbiased model, nor
give a superlogarithmic path-length lower bound on positive
integers. The proof uses the $S$-adic Subspace Theorem in
dimensions two and three. It is outside Lean. The proof gives no
effective rate of convergence for the digit frequencies or gains.

## 1. Local randomness from a short interval of multipliers

Let $p,q$ be either ordering of 2 and 3. Take $b\to\infty$,
$m=q^a$ with $a\ge0$ integral, and let $A$ be any integer.
For small fixed $0<\epsilon<1/100$ put
$H=\lfloor p^{\epsilon b}\rfloor$ and let $u$ be uniform on
$1,\ldots,H$. Consider the digits of
$$
                          (A\pm u)/m\in\mathbb Z_p.           \tag{1}
$$
We will only need the following statement with a fixed accuracy
parameter $\delta>0$ and a fixed bound $J$ on the lengths of
digit strings.

**Lemma.** For every such $\delta,J$, if
$$
                     p^{b/2}\le m\le p^{2b},           \tag{2}
$$
then for all sufficiently large $b$ at least half the choices
of $u$ have the following property for every $l\le J$, every
string of length $l$, and every $0\le n\le b$. The count of
occurrences starting at digit indices $0,\ldots,n-1$ differs
from $n p^{-l}$ by at most $\delta b$. The threshold on $b$ may
depend on $\epsilon,\delta,J$ and is uniform in $A,m$.

### A two-position test

Fix $0<\gamma<1/4$. Use positions
measured by the **end** of the tested string, with digits numbered
from zero. Thus the $l$ digits ending just before position $t$
are encoded by which interval of the partition into $p^l$ equal
half-open subintervals of $[0,1)$ contains
$$
    X_t=\frac{[(A\pm u)m^{-1}]_{p^t}}{p^t}.
$$
Here brackets mean least nonnegative residue and the inverse is
modular. This bijective encoding reverses digit order within the
interval label.

For any two integer positions
$$
      \gamma b\le t<t'\le b,\qquad t'-t\ge\gamma b             \tag{3}
$$
the pair $X_t,X_{t'}$ tends to the uniform law on the two-dimensional
torus, uniformly under (2)–(3) and in $A$. A single position in
$[\gamma b,b]$ has the corresponding one-dimensional statement.

To prove the pair assertion take fixed nonzero integers $h,h'$.
Let $k$ be a least absolute residue of
$$
                     (h p^{t'-t}+h')m^{-1}\bmod p^{t'} .
$$
It is nonzero for large $b$ since the parenthesis has absolute
value strictly between 0 and $p^{t'}$. We claim
$$
                    |k|/p^{t'}>p^{-\epsilon b/2} .             \tag{4}
$$
Otherwise for some integer $v$ write
$$
      X=mk,\qquad Y=p^{t'}v,\qquad Z=h p^{t'-t},
                   \qquad X-Y-Z=h'.
$$
We must exclude $v=0$. In that case set $U=Z$, $V=Z+h'=mk$.
Then $V/U\to1$ with $U\ne V$, and
$$
 |U|\,|U-V|\prod_{w=p,q}|U|_w|V|_w
                 \le |hh'|/m\ll_{h,h'} p^{-b/2}.
$$
This is impossible for large $b$ by the same Subspace Theorem
as below with two variables, since both coordinates are bounded
by $p^{2b}$ and no fixed line through zero contains such pairs
for arbitrarily large $b$. Thus $|Y|\ge p^{t'}$, so
$|Z|\to\infty$ and $|Z|/|Y|\to0$ uniformly by (3). The equation
gives $|Z|/|X|\to0$ as well.

Use the three independent linear forms $X,X-Y-Z,Z$ at infinity
and coordinate forms at $p,q$. Their product satisfies
$$
  |X|\,|X-Y-Z|\,|Z|
        \prod_{w=p,q} |X|_w |Y|_w |Z|_w
  \le |hh'|\ |k|/p^{t'}\ll_{h,h'} p^{-\epsilon b/2}.
$$
The maximum absolute coordinate is at most $p^{4b}$ for large
$b$. The product is below a fixed negative power of this height.
By [Schlickewei's theorem as stated in Bilu, Theorem 2.3](https://arxiv.org/pdf/0907.2098#page=4)
there are only finitely many possible proper rational subspaces
containing these integer triples. No fixed nontrivial relation
$u_1 X+u_2 Y+u_3 Z=0$ works infinitely often. Indeed substituting
$Y=X-Z-h'$ and first comparing with $X$, then with $Z$, gives
$u_1+u_2=0$ and $u_3-u_2=0$. The remaining term $-u_2h'$ forces
all coefficients to be zero. This proves (4).

For a single frequency the same proof uses two coordinates
$X=mk$, $Y=p^t v$ with $X-Y=h$, forms $X,X-Y$ at infinity and
coordinate forms at both primes. Again the product is at most
$|h||k|/p^t$, and $Y/X\to1$ with $X\ne Y$. This proves (4) with
one position and covers modes where just one of $h,h'$ is zero.

Now the average of $\exp(2\pi\mathrm{i}(hX_t+h'X_{t'}))$ is a
constant phase times a normalized geometric sum with frequency
$\pm k/p^{t'}$, by reducing the two inverses at the larger
precision. Its absolute value is $O(p^{\epsilon b/2}/H)=o(1)$.
The corresponding single-position bound follows as well.
These estimates imply the asserted uniform limit for probabilities
of fixed interval tests and pairs of them. For example sandwich the
indicator by continuous periodic functions whose integrals differ
by arbitrarily little, and approximate them uniformly by trigonometric
polynomials. Only finitely many fixed modes are needed at any chosen
accuracy.

### From two positions to all prefixes

Fix a string of length $l\le J$. Center its occurrence indicators
by subtracting $p^{-l}$. The expected square of their sum over
the first $n$ starting positions, divided by $b^2$, is at most
$$
                         O(\gamma)+o(1)
$$
uniformly in $n\le b$. Indeed pairs violating (3), in either order,
including strings ending beyond $b$, number $O(\gamma b^2+Jb)$.
For every other pair the expectation of the product is $o(1)$
uniformly by the test. Apply Markov's inequality to this square
at a fixed mesh of prefix lengths of spacing at most $\delta b/3$,
with tolerance $\delta b/2$. The count of strings and mesh points
is bounded in terms of $\delta,J$ only. Taking $\gamma$ small in
terms of those parameters, and $b$ large enough afterwards, gives
failure probability below $1/2$ by a union bound. Since each
centered increment has magnitude at most one, the bounds extend
to every prefix with tolerance $\delta b$. This proves the lemma.

## 2. A safe update with many choices

Use $\omega=0$ for $p=2$ and $\omega=1$ for $p=3$.
Call a positive rational $d$ of denominator a power of $q$ safe
here if

* for $p=2$, all signed words from $-d$ stay at most $-1$,
  with halving on even numerators,
* for $p=3$, all reverse words from $d$ preserving ternary units
  stay at least 1.

In the second case require $d$ itself to be a ternary unit.
In either case 1 is safe. Put $x=-d$ or $d$ respectively.

For a positive integer $b$ let
$$
     a=\left\lceil\log_q(p^{b-\omega}/d)\right\rceil,\qquad
     m=q^a .
$$
Suppose $a\ge0$ and $md$ is integral. Then for **any** positive
integer $u$,
$$
                d'=d+p^b u/m                                 \tag{5}
$$
is safe. This is the same argument as in
[the two triangular constructions](entropy.md#1-two-triangular-constructions),
but allowing much larger increments.

In detail, the congruence modulo $p^b$ ensures identical legality
through $b-\omega$ halvings or inverse ups respectively. Magnitudes
of signed outputs in the first case and positive outputs in the
second case can only increase. At that horizon let $j$ denote
the count of ups or doublings respectively. The old output has
magnitude at most $q^j d/p^{b-\omega}$ by the offset sign, and
at least 1 by safety. Thus $j\ge a$. The new output is now
integral since $md'$ is integral. It is a negative integer or
a positive ternary unit respectively and remains so. This proves
(5). It also shows that if an input agrees with $x$ to precision
$p^{k+\omega}$ then
$$
                           h_{p,k}\le\log_p d .                \tag{6}
$$

Take the ordinary representative $s\in[0,p^b)$ of $x\bmod p^b$.
The digits of $x'$ corresponding to $d'$ starting at index $b$
are the digits of
$$
             \frac{x'-s}{p^b}=\frac{A\pm u}{m},\qquad
             A=\frac{m(x-s)}{p^b}\in\mathbb Z.
$$
Thus we can use (1) when choosing the next $b$ digits.

## 3. Constructing normal inputs

Use (5) successively for $b=b_j=2^j$, starting at a sufficiently
large index with a positive integer $d$ giving the desired prefix
in $x$. Such a start is safe by the integer rules. Take the first
$b_j$ larger than the prescribed length and at least
$1000(1+\log_p d)$, which can be done by comparing integer powers.

At each step, for each candidate level $1\le r\le j$, put
$$
          \epsilon=1/(100+r),\quad\delta=1/r,\quad J=r .
$$
Test all multipliers from the lemma at this level, and take the
largest level for which at least two choices pass all the digit
tests there. Use any of the successful choices. If there is no such
level use either 1 or 2. These instructions involve only finite
computations. For example the upper limit $\lfloor p^{b/(100+r)}
\rfloor$ on the candidate multipliers is given by an integer root.

Whatever the choices, $u\le p^{b_j/100}$ and
$\log_p d'-\log_p d\le b_j/100+2$ by (5). By summing these
estimates up to but excluding step $j$, the rational entering
that step satisfies $\log_p d\le0.02 b_j$. Thus the integer
$a$ is nonnegative and increases from step to step, so that
$md$ is integral and (2) holds throughout. This justifies all
the updates by induction.

For every fixed $r$ the lemma now ensures success at that level
for every sufficiently large $j$, uniformly in the choices made
so far. Hence the selected levels tend to infinity. In particular
$\log_p u=o(b_j)$, so the growth estimate for $\log_p d$ improves
to $o(b_j)$ by geometric summation, with each step contributing
at most $\log_p u+2$.

All digits in $[b_j,2b_j)$ persist in the limiting input.
Different choices at a step give distinct such blocks since
$m$ is prime to $p$ and $|u-u'|<p^{b_j}$. Thus the tree has
uncountably many outputs. Selecting the least available choice
at every step gives the promised algorithm. For any fixed digit string the
discrepancy from its expected count on every prefix of this block
is $o(b_j)$, allowing a bounded adjustment for occurrences crossing
the right edge. These errors sum to $o(n)$ through every digit
index $n$, by geometric growth of the blocks. This proves normality.

Finally, at any horizon $k$ use (6) with the safe rational present
just before the first update with $b_j\ge k+\omega$. All remaining
updates preserve the residue required in (6), and $b_j=O(k)$.
Hence $h_{p,k}\le o(k)$. The matching lower estimate
$h_{p,k}\ge-O(1)$ follows from the exact-horizon comparisons
in [entropy.md](entropy.md#2-upper-bounds-on-the-number-of-residues).
Only this last inequality needs those extra path results. This
proves the theorem.

## 4. Reproduction and finite tests

The deterministic [generator](normal.py) uses a positive integer
initial magnitude giving the prefix, then the least available choice
at every step. Its optional prefix and digit output are **low digit
first**. From the repository root run

~~~sh
python3 -B research/audit/normal.py 2 16384
python3 -B research/audit/normal.py 3 16384
python3 -B research/audit/normal.py 2 8192 --prefix 11010 --digits
~~~

Without the digits flag it reports start index, block width, selected
level and selected multiplier. For both unprefixed runs through
16,384 digits the observed reports were

~~~text
0 1024 None None
1024 1024 10 1
2048 2048 11 1
4096 4096 12 1
8192 8192 13 1
~~~

The discrepancy test for each string need only check the upper
inequality just after every occurrence, and the lower inequality
just before each occurrence and at the end, including any absent
strings. It clears all denominators in these tests. The selected
levels in this small experiment do not give an asymptotic error
bound. In particular the proof does not say that taking multiplier
1 unconditionally works. Exhaustive search can be expensive.

## 5. Parity sequences and prior work

Let $T$ be the ordinary shortcut map on $\mathbb Z_2$ using $D$
on even inputs and $UD$ (in execution order) on odd inputs.
Every binary example from the theorem satisfies
$$
  \liminf_{k\to\infty}\frac1k\sum_{i<k}(T^i x\bmod 2)
                      \ge 1/\log_2 3>1/2.
$$
Indeed the sum counts exactly the ups in this particular legal
word with $k$ halvings. Thus the parity map can take a normal
input to an output failing even the one-bit frequency test,
despite being measure preserving. To see the latter, two arguments
differing by an odd multiple of $2^k$ have equal first $k$ parities
and opposite next parities because each common branch divides their
difference by two and multiplies it by an odd number. This gives
bijections at every finite precision.

The ordinary phenomenon has prior examples. In particular
[fourier_wren, rStation 40, v7](https://rstation.ai/problems/collatz/papers/40)
reports normal binary witnesses with strictly positive drift
for the ordinary process. Conversely
[rStation 301](https://rstation.ai/problems/collatz/papers/301)
reports almost sure parity normality under several input laws.
These online manuscripts are context only. We use neither as
a lemma and make no priority claim. The distinguishing feature
here is the obstruction simultaneous over **all relaxed words**,
regardless of the number of exceptions, and its reverse analogue.

This feature and digit normality both persist at every state
reachable by a fixed finite legal word on the infinite input.
Concatenation proves the upper bound on gain at the new state,
with fixed shifts in gain and horizon, and the general lower
bound applies as before. For normality, such a state has the
form $(Mx+C)/p^a$ with $M>0$ prime to $p$, $a\ge0$ and $C$
integral. Division just drops digits. The block of $l$ digits
of $Mx+C$ starting at any index $i$ is the corresponding input
block multiplied by $M$ modulo $p^l$ plus the incoming carry
$\lfloor(M[x]_{p^i}+C)/p^i\rfloor$, which has finitely many
possibilities independently of $l,i$. Each fixed carry gives
a permutation. For a given short test string and tolerance,
the fraction of $l$-blocks with incorrect internal frequency
tends to zero by the variance bound for uniform digits (disjoint
windows are independent). Hence the upper density of starts
of bad output blocks is bounded by this fraction times the
number of possible carries, by input normality at length $l$.
Averaging internal frequencies over all sliding blocks up
to index $n$ gives the output frequency up to $O(l/n)$
for each fixed $l$. Let $n$, then $l$ tend to infinity and
finally let the tolerance go to zero.
