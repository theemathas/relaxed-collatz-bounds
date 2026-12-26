# Conditional reverse distances and long loops in sparse progressions

Use the setting and arithmetic restrictions of
[the conditional speed theorem](progressions.md), with counts in
reverse order as in [the reverse speed theorem](../reverse/speed.md).
Thus $n=My+d$, $0\le d<M$, $L=\log_2(MH)$, $y$ is uniform on the
integers $H\le y<2H$, $H\ge2^{\delta L}$ and the part of $M$
outside a fixed finite set of primes $S$ including 2 and 3 is at
most $H^{1-\delta}$. Require $n$ to be a unit modulo 3. If $3\nmid M$
condition on this, losing a bounded factor in probabilities. Otherwise
assume $3\nmid d$.

Write $\alpha=\log_2 3$, $c_R=c_{\rm rev}\ln2=(1+\nu)/(\alpha-\nu)$
with $\nu$ from the reverse speed theorem. For an initial unit $n$,
$B_a(n)$ denotes the fewest doublings through exactly $a$ inverse
ups with all states units, ignoring positivity. Set
$$
     A=\max(0,v_3(M)-1),\qquad P=B_A(n),\qquad r_0=\alpha A-P.
$$
Here $P$ is fixed on the progression since $B_0=0$ and the
test for $A>0$ depends only on the first $A+1$ trits.

**Theorem.** For every fixed positive $w$, with $d(w,n)$ the
shortest directed distance,
$$
        \boxed{\displaystyle
              d(w,n)=A+P+c_R(L-r_0)+o_P(L).}                  \tag{1}
$$
For each fixed tolerance $\epsilon L$ the lower and upper failure
probabilities are $O(e^{-c_1L})$ and $O(e^{-c_2\sqrt L})$,
uniformly with $S,\delta,w,\epsilon$ fixed. The proof uses the
[reverse construction](../reverse/proof.md) and the same Subspace
Theorem input as the forward conditional speed proof. It is
outside Lean.

### Consequences

Write $D=1/\ln2+1/\ln3$. For every fixed source $w$,
$$
    \limsup_{\substack{n\to\infty\\3\nmid n}}
                d(w,n)/\ln n\ \ge\ c_{\rm rev}+D.              \tag{2}
$$
Use $M=3^j$, $d=1$, $H=2^{\lceil \eta j\rceil}$
with fixed $\eta>0$, then let $\eta$ decrease to zero.
Every reverse word through $A=j-1$ inverse ups preserving units
is legal from the positive input 1. It stays positive there since
an inverse up on a positive integer can reach a nonpositive unit
only by first leaving the positive integers, which is impossible
when zero is forbidden. Thus its gain is nonpositive by the
nonnegative reverse offset, giving $P\ge\alpha A$.

For shortest nonempty loops $\ell(n)$,
$$
     \limsup_{\substack{n\to\infty\\3\nmid n}}
                  \ell(n)/\ln n\ \ge\ c_*+c_{\rm rev}+D.        \tag{3}
$$
Use $M=2^j$, $d=M-1$, $H$ as before. The forward worst-case
construction still works on the units, and (1) gives the full
typical term from 1 back to $n$. Apply the
[loop identity](../reverse/distances.md).

There is a two-endpoint version with **twice** the excess. One can
choose $n<w$ with $w/n\to1$ and
$$
       \limsup d(n,w)/\ln n\ \ge\ c_*+c_{\rm rev}+2D .         \tag{4}
$$
Indeed for fixed $\eta>0$ take $H=2^{\lceil\eta j\rceil}$,
$k=\lfloor j/\alpha\rfloor$, and
$$
        n=2^j y-1,\qquad w=3^k\lceil 2^j y/3^k\rceil+1
                           \qquad (H<y\le 2H).
$$
The forward formula applies to $n$ and (1) to $w$, except for
$o(H)$ choices of $y$ in total. For $w$ the variable multiplier of
$3^k$ runs injectively in $[H,8H)$, covered by three dyadic intervals.
Both identities thus yield the typical term plus their forced
prefix penalties of at least $(1+1/\alpha)(j-O(1))$ each.

Since $\ln(w/n)=O(1/H)$, the linear-forms argument for
[affine families](../reverse/distances.md#2-affine-families)
applies verbatim at limiting ratio 1. In fact all positive-length
count pairs $a,b$ with $a+b\ll(\ln n)^2$ have
$|a\ln 3-b\ln2|\gg(\ln n)^{-C}$ for a fixed $C$ by
[Baker and Wüstholz](https://doi.org/10.1515/crll.1993.442.19),
whereas $1/H$ is exponentially small in $j$. Thus a shortest path
must have a unit of size at most a fixed power of $\ln n$ by (3)
of the distance proof, giving
$d(n,w)\ge d(n,1)+d(1,w)-o(\ln n)$ by its (4).
Letting $\eta$ decrease to zero along successive large examples
gives (4).

## 1. Exact inverse-up budgets

**Lemma.** For every unit $x$ and integer $j\ge0$,
$$
                      B_j(x)\le \alpha j+O(1).                 \tag{5}
$$
All tests here are on ternary residues, so a very large positive
representative can always be chosen. The point is to retain
bounded loss at every prescribed horizon, including in the middle
of a long nonlocal descent.

To prove it, consider a single bounded-factor decrease from a
large positive representative $x$ as constructed in
[Sections 1–3 of the reverse proof](../reverse/proof.md). If its
final inverse-up count is $m$, for **each** $0\le j\le m$ we
give a possibly different reverse word through $j$ inverse ups
with gain $\ge -C$ for an absolute constant $C$. For a bounded
local descent this follows by truncation. We detail the other case.

In the first displacement test there are a dyadic rational
$e\in[1/2,4.81]$ with $2^s e$ integral and $k=v_3(x-e)$.
The first $s$ is bounded absolutely. At a replacement the current
word from $x$ to the new testing point has consumed $i$ inverse
ups and $b$ doublings, with $2^b/3^i$ bounded above and below
absolutely. The new displacement has $s=b+s_e$ with $s_e$
bounded absolutely, and the new $k$ is at least $i$ by the
replacement congruence. Thus at every displacement test, including
the first with $i=0$, we have
$$
                   s\le\alpha i+C_0,\qquad k\ge i.
$$
At the end of that test either the construction finishes with
$m\le k+O(1)$, or the next replacement has $i_{\rm next}=k+O(1)$.
Indeed each direct or switching word consumes at most $k$ inverse
ups before bounded local continuations, and switching consumes
exactly $k$. Therefore the intervals $[i,k]$ and bounded
extensions to their right cover all the required $j$. Reverse
words with good gain through $i$ are given by the current testing
prefixes, or the empty word for $i=0$.

For $i\le j\le k$ with $j-i$ sufficiently large select integers
$j-C_1\le j'<j$ and $b'$ with
$$
            5.7< e\,R <6.2,\qquad R=2^{b'}/3^{j'}.
$$
A fixed $C_1$ suffices by irrational rotation of
$j'\alpha\bmod1$ and compactness, since the allowed logarithmic
interval has a fixed positive length independent of its translate.
Here $R\asymp1$, $R>1$, $j'\ge2$ and $b'\ge s+7$, enlarging
the lower bound on $j-i$ if necessary.

The integer $x'=5+R(x-e)$ is positive, congruent to $5\bmod128$
and a unit since $j'<k$. The [upstream criterion](https://github.com/Leeham06972452/relaxed-collatz-conjecture/blob/c647b37ea852839c70535d32f80eba1755bf1cbe/paper.tex)
applies from $x'$ to $x$, using the offset $e R-5$ in
$I_5=[113/200,282/200]$ from the
[external table](https://github.com/Leeham06972452/relaxed-collatz-conjecture/blob/c647b37ea852839c70535d32f80eba1755bf1cbe/windows.txt).
This gives a reverse word through $j'$ inverse ups with bounded
gain loss. Every intermediate state is a unit since both endpoints
are. To fill the bounded number of missing inverse ups use the
greedy step of [the reverse speed proof](../reverse/speed.md#1-the-residue-model),
with at most three doublings per inverse up. The same greedy filling
handles $j$ close to $i$ and the bounded extensions beyond $k$.

Now take the representative so large that every reverse word with
at most $j$ inverse ups stays above the threshold of the local test
throughout. This is possible by the lower bound $x/3^j-1/2$.
Concatenate complete decreases, each of positive gain and consuming
at least one inverse up, until one would meet or exceed $j$. Use
the preceding argument in this last decrease. Reducing to the
original residue class modulo $3^{j+1}$ proves (5).

In particular the maximum gain $r_*$ through **at most** $A$
inverse ups differs by at most a constant from $r_0$.
Extend any path of fewer inverse ups by (5) for the remaining
count. The concatenated path still has the required residue
precision. Hence $-C\le r_0\le r_*\le r_0+C$, and a word
realizing $B_A$ ends within a constant of its maximum previous gain.

## 2. Fresh trits for tests at records

Let $a,b=O(L)$ be deterministic counts with $a\ge A$,
$r=\alpha a-b$, and let $h\ge1$ satisfy
$$
             \alpha(h+1)\le\delta^2 L/10,\qquad
                      r+\alpha(h+1)\le L .
$$
For every class $i\bmod 3^{h+1}$ we have
$$
       \Pr(\lfloor2^b n/3^a\rfloor\equiv i\bmod3^{h+1})
                                \ll 3^{-h-1}.                   \tag{6}
$$
As before the bound is uniform for large $L$.

Here are the changes to
[the arithmetic test](progressions.md#a-uniform-residue-test).
Write $M=3^k M_0$ with $3\nmid M_0$. The slope in $y$ is
$\lambda=2^b M_0/3^{a-k}$. For $\lambda\le1$ the identical
counting proof works since $\lambda H=2^{L-r}\ge3^{h+1}$.
For $\lambda>1$ the normalized slope is
$$
             \lambda/3^{h+1}=2^b M_0/3^{a-k+h+1}.
$$
The exponent in the denominator is at least $h$, even when $a=k-1$.
If the denominator is $\le H$ then full periods are uniform
grids of that many points and each interval of length $3^{-h-1}$
holds at most three times its expected number, with at most an
extra factor two for incomplete periods. If it is $>H$, use exactly
the same approximation as before with $Q=\lfloor H^{1-\delta/4}\rfloor$,
now on this normalized slope. A small denominator $q\le H^{\delta/4}$
would give $X=q2^b M_0$, $Y=p3^{a-k+h+1}$ with
$$
 |X|\,|X-Y|\prod_{v\in S}|X|_v|Y|_v\le q H^{1-\delta}/Q.
$$
As before $Y/X\to1$, and equality is impossible by the denominator.
Thus $q>H^{\delta/4}>3^{h+1}$, and counting near a translated grid
proves (6). Conditioning on units where necessary costs a bounded
factor.

Fix $0<p_-<\nu<p_+<\alpha$. On unbiased ternary unit residues
the fraction violating
$$
                         p_-h\le B_h\le p_+h                    \tag{7}
$$
is exponentially small in $h$ by
[Sections 1 and 3 of the reverse speed theorem](../reverse/speed.md).
For the lower tail, $B_h\le p_- h$ gives gain at least
$(\alpha-p_-)h$ at doubling cost per gain at most
$p_-/(\alpha-p_-)<\nu/(\alpha-\nu)$.

At a gain record, or within a constant of the previous maximum,
the reverse state is
$$
                    x=n2^{-r}-Z,\qquad 0\le Z=O(L)
$$
by the offset formula in that theorem. Hence, by (6) and a union
bound over counts, integer shifts and horizons, except on probability
$O(L^4 e^{-c_3 h_0})$, (7) holds at **every** such position
with $a\ge A$, unit state, counts bounded by a sufficiently large
constant times $L$, and every admissible horizon $h\ge h_0$.
No conditional assumption on an actual intermediate state is needed.

## 3. Proof of (1)

It suffices for the lower bound to treat paths of length $O(L)$.
Read backwards from $n$. As in
[Section 4 of the reverse speed proof](../reverse/speed.md#4-transfer-to-physical-paths),
one may stop on a unit at most $3w+1$, by removing a final inverse
up and terminal doublings if $w$ is not a unit. A gain at least
$L-O(\log L)$ must have occurred by then. The first passage to
$r_*+1$ thus occurs, since $r_*\le\alpha A+C\le (1-\delta)L+C$.
It consumes at least $A+P$ operations and ends at gain
$\le r_0+C+1+\alpha$.

Take $h=\lfloor\lambda_0 L\rfloor$ for a sufficiently small fixed
$\lambda_0>0$ and $g=(\alpha-p_-)h$. From each current record
while $r+2\alpha h\le L$, mark the next passage to $r+g$.
It has local gain in $[g,g+\alpha]$. On the simultaneous good
event with $h_0=\lceil g/\alpha\rceil$, this segment requires
at least $h$ inverse ups. Indeed with $j<h$ it would have
$j\ge g/\alpha$ and gain at most $(\alpha-p_-)j<g$ by (7).
Thus it costs at least $(1+p_-)h-\alpha$ operations. The number
of segments is at least
$$
               (L-r_0-2\alpha h-O(1))/(g+\alpha).
$$
Taking $p_-$ close to $\nu$, $\lambda_0$ small and $L$ large
proves the lower bound with failure probability exponentially
small in $L$.

For the upper bound start by realizing $B_A(n)$, at cost $A+P$.
It gives a positive path since $n/3^A\ge H$ and even ignoring
doublings leaves every state at least $n/3^A-1/2$. Take
$h=h_0=\lfloor\lambda_0\sqrt L\rfloor$. While
$r+2\alpha h\le L$, use (7) and take the reverse word through
$h$ inverse ups with at most $p_+ h$ doublings, stopping at
first passage to additional gain $(\alpha-p_+)h$. The entering
state is at least $3^{2h}-O(L)$, so positivity again holds.
Each new starting gain exceeds all intervening gains and stays
within a constant of the previous maximum. Thus the argument
continues for at most
$$
                    (L-r_0)/((\alpha-p_+)h)+1
$$
segments of cost at most $(1+p_+)h$ each. These bounds justify
the $O(L)$ count restrictions throughout. Failure probability
is $O(e^{-c_2\sqrt L})$. At the end the unit is at most
$3\cdot3^{2h}$, so the [reverse quadratic bound](../reverse/proof.md)
finishes from the fixed source at additional cost $O_w(h^2)$.
Taking $p_+$ close to $\nu$ and $\lambda_0$ small proves (1).

