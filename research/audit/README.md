# Independent checks of the historical argument

I found no fatal defect in the conclusions of
[Proof.md](../initial/Proof.md), under its stated dependencies. I checked
the mathematical argument, including the tentative determinant proof,
read the finite programs, reproduced their output, and independently
checked the four finite conditions and the 27-bit average. These notes
are a mathematical and computational review. The formal proof status
is documented separately with the Lean project.

The upstream reference throughout is
[On the Relaxed Collatz Conjecture, revision c647b37](https://github.com/Leeham06972452/relaxed-collatz-conjecture/tree/c647b37ea852839c70535d32f80eba1755bf1cbe).
Use its Proposition 1.2 with exactly the supplied table. I checked the
applicability of the proposition in the draft against the manuscript and
the Lean statements, including the translation between scales.
Upstream peels off final halvings until the ratio is in
$[133/200,266/200)$, then removes two outer blocks whose combined
up count is positive and leaves at least two ups. The strip covering
ensures the middle endpoints are integral, the target a unit modulo 3,
and the middle ratio and window suitable for induction. The small cases
use restricted strips and 16 direct offsets. Upstream's Lean certificate
uses native evaluation. Both upstream Python checks passed here.

## Reproduction

Run these commands from the repository root in Bash with GNU C++17
and Python 3.12, with assertions enabled. Keep scratch output untracked.
The input table is read from the external checkout.

```sh
set -eu -o pipefail
up="$RELAXED_COLLATZ_UPSTREAM"
test "$(git -C "$up" rev-parse HEAD)" = c647b37ea852839c70535d32f80eba1755bf1cbe
(cd "$up" && python3 -B verify.py && python3 -B crosscheck.py)
mkdir -p scratch/review
cp research/initial/*.{cpp,py,sh,txt} scratch/review/
(cd scratch/review && sh run.sh > out && diff -u expected-output.txt out)
for name in search density lookahead; do
  g++ -O3 -std=c++17 -Wall -Wextra research/audit/$name.cpp -o scratch/review/$name
done
scratch/review/search | python3 -B research/audit/local.py > scratch/review/local.txt
python3 -B research/audit/chains.py > scratch/review/strips.txt
scratch/review/density
scratch/review/lookahead
```

The historical checks produced no diff. Upstream checked 71,958 pairs
and its independent polygon checker also passed, including all
21,671,439 small-case combinations. The independent programs here
reported 483,091 local words and 3,259 shadows, the loop pass and 148 rectangle
leaves at maximum depth 14, the same average numerators at every depth 1 through 27, and
drift numerators 836,564 and 835,086 with denominator 2,097,152 for
18 and 24 bits. The two temporary text files are also useful in Lean.

## Checks of Sections 1, 2, 3 and 5

**Coordinates.** In a word with $a$ ups and $b$ halvings, changing the
input by $2^b t$ changes a prefix value by $3^{a'}2^{b-b'}t$ for
prefix counts $a',b'$. This is even before every halving, including the
last one. Signed words therefore lift. To apply Proposition 1.2 with
negative endpoints first translate upward by a large positive multiple
as in Section 1. The row is unchanged when $128\mid t$, the endpoint
unit condition is unchanged since $a\ge 2$, and the normalized offset
is unchanged. Translate the word back. Every actual word from positive
input stays positive. Substitution of the endpoint of a legal prefix
gives (1) with $I_z=[(L+100)/200,(H+100)/200]$ on each component
of the row in the upstream input file. In particular both the initial
and replacement tests use the same shift by 100 as the pinned Lean
parser.

**Local alternative.** At each additional input bit the historical
program tests the next parity correctly. The forced $U$ on odd
and additional pairs $UU$ on even update the numerator offset by
$3c+2^{b-1}$ and $9c+2^{b+1}$ respectively before halving number
$b$. Testing the local bound at that halving is valid throughout
the whole lifted residue. Every parent has both children tested,
including at depth 115. A pruned state cannot close a missing
child. The only products whose unsigned wraparound matters use just
low bits modulo $2^b$ with $b\le115$. Powers through $3^{80}$ fit
128 bits. The shadow index satisfying the while condition is at most
57, $h(0)=0$ is handled by zero initialization, all exact offset
updates have overflow guards, and $3(2^b-3^a)$ fits whenever tested.
The C++ exit status is checked by the shell.

In the independent version [search.cpp](search.cpp) produces words
by actually tracking endpoints and parent pointers. The search is
untrusted. [local.py](local.py) recursively parses leaf depths, always
visiting both binary children at internal nodes, and replays every
letter at the smallest nonnegative representative using Python integers.
It checks parity, the counts, the offset inequality, or the complete
shadow conditions including the ceiling. The emitted certificate uses
the halving depth followed by the up count and a binary word, least
significant bit first with $U=1,D=0$ and a final 1 sentinel, or by
the seven shadow witness integers $i,J,a,b,p,q,c$.

**First shadow.** A shadow $x\bmod 2^k$ with $k=h(i)+26$ preserves
all prefix decisions with $q\le2$ and the window row because
$k-q\ge7$. The test uses $a\ge i+1$, $b\le k$, so the target
$(3^a x+3^{a-i}J)/2^b-1$ is integral and is $-1$ modulo 3. The
prefix leaves $a-p\ge2$ and $b-q\ge0$. The numerator tested by
the historical code divided by its denominator is exactly
$200(3^p(d-R)-c)/2^q$. The independent test constructs the target
integer and checks the remaining comparison there. Both tests cover
every emitted shadow, the required finite set. A claim about arbitrary
pairs satisfying just the shadow inequality would need a different
quantifier.

**Loops.** The finite paths start at $-1$ and for $k=0$ the empty
word is permitted. For $k\ge16$, the trial count
$\lfloor k/\log_2 3\rfloor+j$ is at least 11, leaving at least two
ups and seven halvings after the prefixes. The offset $1-s$ gives
the signed endpoint $-1$. The intervals after scaling by $3^j$ cover
$[1,3]$, hence cover every required phase, including endpoint cases.
The requirement $s\le1$ also follows from nonnegative offset.

**Replacement.** The hypothesis $3^i(x+d)\in 2^{h(i)+19}\mathbb Z$
implies the target $z$ is integral, $z\equiv-m\pmod3$ since $a\ge1$,
and $2^{19-b}\mid z+m$. The shift is exact enough even when a suffix
uses every remaining halving. Lifting a signed suffix ending at $-v$
gives $(x+d)/R_f-v$ on the positive path. Positivity holds throughout
once $x$ exceeds a fixed bound. For the main word $i+a\ge13$ and
$h(i)+b\ge20$, whereas prefixes use at most 11 ups and at most 10
halvings, always retaining at least seven known bits for the row.
The suffix routine uses genuine paths starting at $-m$. Keeping a
cheaper path with the same endpoint and halving count is safe, and
the reported best gain is attained within the permitted budget.

In the historical sweep, fixed-point lower bounds on $R$ round down
and upper bounds round up. Required thresholds round up. Usable
offset intervals round inward because the upper endpoints are
positive. If the guaranteed range of $R$ is $[v,V]$, a merged interval
$[L,H]$ for $d-mR$ covers $[L+mV,H+mv]$ for **every** phase in the
slab. The intervals in a table have increasing left and right
endpoints, so the predecessor search only extends coverage with an
interval that reaches the current point. Requiring a left endpoint at
most the current point handles touching boundaries. An omission by
pruning could only impede success. The cap $5/2$ when $m=1$ and the
lower bound on $R$ is small allows the first conclusion if the actual
$R<1.001$. If instead $R\ge1.001$ the empty suffix works. For each
failed slab the code splits the phase or passes both lifts of the
input residue to the next depth.

For arithmetic safety, every tested base ratio is at most 8, and the
phase is at most 2. The product before division by the scale $10^9$
can exceed signed 64 bits but is evaluated in 128 bits. The resulting
upper bound times $m\le63$ fits signed 64 bits. Even without the
prefix ratio test, an offset endpoint is at most
$(1/2+1.7)2^{10}$ since $c/3^p\le 2^q/2$. These endpoints, thresholds,
sums and scaled caps fit comfortably. Prefix counts, suffix counts
and the bisection call count are bounded by the explicit enumeration
depths. No floating-point bound is used.

The separate checker [chains.py](chains.py) handles both C and D.
It uses the common denominator $1000\cdot 2^{16}3^{24}$ for D, so even
the phase multiplications and the suffix thresholds are exact. For
a slab $[t_0,t_1]$ it follows one sequence of **individual** strips,
checking the same strip at both endpoints. A strip contributes
$[L+mR,\min(H+mR,\mathrm{cap})]$, with the same cap chosen conservatively
for the entire slab. Starting from 1 at both endpoints, the new left
edge is at most the previous covered height and the new upper edge
extends coverage. Interpolate the two guaranteed heights linearly
between the endpoints. The lower edge is affine, and both the
uncapped upper edge and the cap are affine, so the interpolated heights
remain valid throughout. A successful chain reaches 8 at both ends.
Rejecting a chain only leads to more subdivision. The emitted lines
are $(k,n)$ for a residue leaf with $n$ slabs, then the scaled right
endpoint and strip count per slab, then
$(a,b,m,p,q,c,l,r,A,B,E,v)$ per strip. Here $l,r$ are shifted window
endpoints and $3^A m-E=2^B v$ for the signed suffix. Residues are
depth-first, lower lift first. The phase denominator is $2^{16}$.

**Iteration.** One local success has ratio from a finite set strictly
above 1 and satisfies $Y-3\le(x-3)/R$. Otherwise, after a loop, the
extra halving is legal since $3^j t_0-1$ is even. The lower bound
$2(0.151)(0.026)=0.007852>1/128$ is strict. Appending local words
multiplies the ratio by at least a fixed factor greater than 1 and
adds at most three times its increase to the normalized offset. The
new shadow gives a parameter growing by at least $1/256$, and its
upper bound $2.5+5.5(1.001)-3.5/128$ is less than 8. The cumulative
counts obey $B\ge h(A)-7$ exactly, including the ceiling, and
$h(A+j)\le h(A)+h(j)$, leaving the required 19 extra bits.

Discarding a word on replacement does not discard the count bound.
The next main up count is the previous cumulative up count plus the
bounded shadow and replacement indices. The loop lengths are
$O(\ln x)$ in terms of the **original** input because every replacement
returns to the same bounded ranges of $d,R$. There are at most
384 returns with a growing parameter. Successful final ratios are
bounded above and uniformly above 1, and offsets divided by the ratios
are bounded, including in the signed suffix case. This yields uniform
contraction for large inputs. Geometric iteration and a bounded
maximum finishing cost for the finite small set give the quadratic
theorem.

## Checks of Sections 4 and 6

The sparse expression is preserved after replacements. In particular
the change in $d$ after a loop and a bounded group of local words is
a bounded ratio times one of finitely many rational numbers. The
ratio has nonnegative exponents of logarithmic size. Signed suffixes
and initial successes require only a bounded number of extra terms.
For growing block size concatenate these expressions with earlier
ratios absorbed into their units, keeping one fixed coefficient
alphabet. Each earlier ratio lies in a fixed positive compact range.
This gives the uniform bounds used in Section 6.1.

For Section 4 the fixed-dimensional statement matches
[Y. Bilu, *The many faces of the Subspace Theorem*, Theorem 2.3′](https://smf.emath.fr/sites/default/files/2024-10/AST317__sample.pdf).
The forms are independent at each place. Outside $S$ the coordinates
are integral and the units have absolute value 1. The projective
height is at most $x^{O_l(1)}$ by the exponent bounds. The product
of the forms is at most $x\,2^{-B}$, so choose the theorem's exponent
strictly smaller than the available saving divided by a fixed height
exponent. Recombination after finding a rational subspace leaves a
subset of the same units, with fixed rational coefficients on a
subsequence. Since the unit coordinates are bounded in the real
absolute value for fixed $l$, the relation cannot involve $x$.
The zero-term case contradicts $2^B\mid x$. The threshold obtained
this way depends on $l$, so the order of limits in the draft matters.

For the elementary determinant argument I checked the following
points in particular.

* In Section 6.1 the bin loss is at most $(C M^2)^M$ times a fixed
  alphabet loss and a factor $M+1$. Column normalization has
  denominators at 2 and 3 bounded by the two indicated powers.
  The selected basis spans all original unit columns over the
  rationals. Thus replacing the start column by the right-hand side
  of the block identity leaves the determinant unchanged, even with
  different $A,B$ on each row. The old determinant controls the odd
  denominator. The new expression controls the valuation at 2.
  Together they give the claimed contradiction.
* In Section 6.2 any real dependence among rational columns yields
  a rational one. After omitting zero coefficients a tie of two
  minimum valuations on a row fixes the difference of the binary
  exponents for that pair. Its real size bounds leave only $O(M)$
  ternary differences. Each merging step thus loses at most
  $O(M^3)$ in row count, and the process terminates with independent
  representatives, even if taking subsets creates further dependence.
* The normalized minor has denominator at most $2^{2kh+O(kM)}$,
  which suffices for the lower bound. Cofactors and normalized
  entries on all remaining rows cost at most $2^{O(M^2)}$. The
  group containing the distinguished index, if proper, has size
  $j\le k-1$, so $D_j\le D_k/2$. The bound on its contribution
  contradicts minimality with the correct inequality direction.
  Large changes in the merged coefficients are harmless because
  the largest coefficient is chosen afresh at each stage.
* From $r\ge L^{1/2}$, $D_1\gg M^2$ and the stated Cramer estimates
  hold. Each reduction loses at most a factor
  $\exp(k\log(L/r)+O(M^2))$. The recurrence for $F$ therefore
  controls the next row count from the previous one. Since
  $k+1\le3^{k-1}$ for $k\ge2$, induction gives
  $F=O(3^M M^3)=o(\log L)$ throughout for sufficiently small fixed
  $c$. This justifies the row lower bound without circularity.
  Fewer than $L/M^2$ expensive blocks of cost $O(mL)$ and
  $O(L/m)$ cheap blocks of cost $O(L)$ give the stated saving.

## Checks of Sections 7 and 8

The 27-bit recurrence tries all legal ways to reach the first halving.
The additional pair of upward operations changes the next state from
$z$ to $9z+2$ exactly. The current best is attainable so it is safe
to stop as soon as the pair cost reaches it. On odd inputs the first
up is forced and leads to an even row already filled. Counts fit in
one byte since the ordinary rule costs at most 27 ups. The largest
historical products $9z+2$ and $3x+1$ are less than $2^{30}$, and
the sum fits in 64 bits. The independent program
[density.cpp](density.cpp) solves the same finite optimization by
decreasing relaxation. An even input can either halve now or do
two ups, leaving the same halving budget at $9x+4$. Every current
estimate is attainable, and at stationarity every additional chain
of pairs is bounded below by the computed value by iterating this
inequality. This verifies the minimum and the sum.

The fixed-block choices depend only on the current low 27 bits.
Conditional on these bits an odd multiplier permutes the remaining
residues, giving genuine independence throughout a fresh stage.
For the first bad stage, uniformity is unnecessary. At a completed
boundary all previous prefix ratios are at most $2^{27}R_*$ because
every completed stage is a record at block boundaries. This gives
the stated additive error in $y=n/R_*+O(\ln R_*)$. The crossing
argument can equivalently be proved by induction. If $R_*\le4N/y$
at an active boundary, then the next ratio is at most $4N/\sqrt y$.
Thus its logarithm is $O(\ln N)$ and, if still active, the next
value is much larger than that error. This gives the same
$4N/y_{\rm next}$ bound. The counts fix the ratio, so counting
possible starting integers in an interval of length
$O((N/y)\ln N)$ is sufficient without a union over individual words.

The proposed $k=1$ corollary is correct. Use the same proof with
mean $1/2$ and choose the allowed fraction just above $1/2$. The
constant tends to $3/\ln(4/3)$ from above. The only possible
exceptions are in the $o(\ln N)$ terminal part. A stronger version
and a corresponding lower bound are in [density.md](density.md).

Finally in Section 8 the auxiliary input stays odd and decreases
strictly. The last preterminal input is at least 3 and
$d_{j-1}<R_{j-1}$, giving $d_j<n$. On each comparison stretch
the difference after a $U$ is three times the previous difference
minus 1, still positive. Halving preserves the strict gap since
both resulting values are integral. At the switch the new
comparison increases. Its integrality follows from
$a\ge A_i$ and divisibility by the unspent power of 2. The positive
integral gap is at most $d_{i+1}3^a/2^b$, hence
$2^b/3^a\le d_{i+1}<n$. The actual value is at least
$n3^a/2^b>1$. At the last halving of a stretch the extra strict
inequality $d_{i+1}<R_{i+1}$ gives $a>A_{i+1}$, justifying the
next stretch. A path that stops partway is also excluded. The
lower bound is necessary for every path and does not itself
construct any path.
