# A polynomial time obstruction below the critical exception rate

Write $\alpha=\log_2 3$ and use the critical rate and notation of
[the reverse tradeoff theorem](tradeoff.md). Its logarithmic time
cutoff can be extended to a small fixed **power of the input**.

**Theorem.** Fix any $0\le\rho<\rho_*$. There is $\eta>0$ such
that, except for $O(N^{1-\eta})$ targets $x\in[N,2N)$ prime to 3,
**no** positive source $w\le N^\eta$ has a path to $x$ with
$$
            \text{length}\le N^\eta,\qquad
            \text{exceptions}\le\rho\log_2 x.                  \tag{1}
$$
In particular this holds for any fixed source, including 1. A
positive density of subcritical targets cannot be rescued by
allowing a subpolynomial number of operations. This does not exclude
arbitrarily long paths. The exact exponent $\eta$ is not optimized.
The proof is outside Lean. The external input to this note is (6)
of the reverse tradeoff proof and the definitions there.

The issue with long paths is that even a single excursion to very
large states may consume far more trits than there are in the input.
We test just the last part of the return from such an excursion.
The start of this test may be very large. The extra factor in the
count is paid for by retaining the **whole** dependence of the word
count on its gain.

## 1. A run estimate

In reverse order let $a,b$ count inverse ups and doublings. The
surrogate exception count $e$ is the sum of $\lfloor l/2\rfloor$
over the $b+1$ runs of inverse ups of lengths $l$ (possibly zero).
It never exceeds the actual exception count on any word segment.

There are constants $\delta,\kappa>0$ such that for all large $h$,
uniformly for $0\le b\le\alpha h$, the number of abstract words
with $a=h$, $b$ doublings and $e\le\delta h$ is at most
$$
                              2^{b-\kappa h}.                 \tag{2}
$$
Indeed the generating function in undetermined run count gives
the following upper bound for fixed $b$, for any $s>1$ and
$0<y<s^{-2}$,
$$
             s^{-h} y^{-\delta h}
                    \left(\frac{1+s}{1-ys^2}\right)^{b+1}.
$$
Divide by $2^b$. First choose $s>1$ close to 1 so that
$-\ln s+\alpha\ln((1+s)/2)<0$ by the derivative at 1. Then
choose $y>0$ sufficiently small and finally $\delta>0$ sufficiently
small. This proves (2). Each word requires a single residue of its
starting integer modulo $3^h$, by integrality at the end.
Consequently if $g=\alpha h-b$, among integers $1\le z\le Z$,
$Z\ge 3^h$, at most
$$
                         2Z\,2^{-g-\kappa h}                  \tag{3}
$$
admit even one of these continuations. Positivity and preservation
of units need not be tested for this upper bound.

## 2. Cutting at records

Fix $\rho<\rho'<\rho_*$. Write $L=\log_2 N$, $T=N^\eta$, and
take a small fixed $\beta>0$ such that $(1-2\beta)\rho'>\rho$.
Choose $h=\lfloor\xi L\rfloor$ with $0<\alpha\xi<\beta/4$.
Then choose $H=\lambda L$ with $\lambda>0$ small enough that
$\rho'H<\delta h$. The power $\eta>0$ will be taken sufficiently
small at the end, in particular $2\eta<\beta$.

Suppose a path as in (1) exists. Read it backwards from $x$ and use
only units. If $3\mid w$, stop in reverse just before the last
inverse up, dropping it and the final doublings. The new endpoint
is at most $3w+1$ and all retained states are units. A path without
any up is impossible from such a small source.

At cumulative gain $s=\alpha a-b$ and current state $z$ the
exact identity is
$$
                  x=2^s z+\frac13\sum_i 2^{s_i},               \tag{4}
$$
where $s_i$ are gains just after earlier inverse ups, including
the current one if applicable. Thus the maximum gain is at least
$L-\log_2(3T+1+T/3)>(1-\beta)L$ for large $N$.

Start at gain zero. From each mark take the **first** gain increase
of at least $H$ relative to that mark, repeating until gain
$\ge(1-\beta)L$. All marks are records and increments are in
$[H,H+\alpha]$, so there are at least $(1-2\beta)L/H$ segments
for large $N$. Here and below the final mark has gain
$\le(1-\beta)L+H+\alpha$. Choose also $\lambda<\beta/4$.
Every mark of gain $r$ has $N2^{-r}\ge N^{\beta/2}$ for large $N$.
At least one segment has actual exception count at most $\rho'H$,
by summation and (1).

### Short segments

If this segment has at most $h$ inverse ups, its doubling count
is at most $\alpha h$. In the notation of
[the penalty bound (6)](tradeoff.md#3-exponential-lower-deviations-with-a-penalty),
take $\gamma$ a sufficiently large fixed number so that
$$
              \alpha\xi/\lambda+\gamma\rho'<v_0<
                    \gamma\rho_*\le V_R(\gamma)
$$
for some $v_0$. Thus reaching gain $H$ with this charge has
probability $O(2^{-cH})$ on unbiased unit trits, for some $c>0$.
The event restricted to at most $h$ inverse ups can be tested using
$h+1$ trits. If $s$ is the starting mark's gain, we have
$z\le 2N2^{-s}$ by (4). Since this upper limit is larger than
$3^{h+1}$, at most $O(N2^{-s-cH})$ starts $z$ pass the test.

At fixed cumulative counts for this start, (4) allows
$O(T2^s)$ inputs $x$ per $z$, because all prior gains were at most
$s$. There are $O(T^2)$ choices of counts, so the number of
targets of this kind is $O(N T^3 2^{-cH})$.

### Long segments

Otherwise take the suffix of the segment starting immediately before
its last $h$ inverse ups, with the intervening doublings. Write $r$
for the gain at its end, $g=\alpha h-b$ for the gain on this suffix
and $s=r-g$ for the gain at its start $z$. Since $r$ is a record,
$g\ge0$ and $b\le\alpha h$. Its surrogate charge is at most
$\rho'H<\delta h$. By (4) and (3), using $Z=2N2^{g-r}\ge3^h$,
there are at most
$$
                4N 2^{g-r}2^{-g-\kappa h}
                       =4N2^{-r-\kappa h}
$$
possible starts $z$ at fixed counts. This is where retaining $2^{-g}$
in (3) matters. There is **no** lower bound of zero on $s$.

For fixed counts and $z$, (4) allows $O(T2^r)$ targets $x$,
since all prior gains are bounded by $r$, possibly much larger than
$s$. Counting both pairs of cumulative counts costs at most $O(T^4)$.
Thus the number of targets of this kind is $O(N T^5 2^{-\kappa h})$.

Taking $\eta>0$ so small that $4\eta<c\lambda$, $6\eta<\kappa\xi$
and $2\eta<\beta$ proves the theorem. No probability estimate was
conditioned on the path actually passing through an intermediate
state.

## 3. Nonempty loops and pairs

The polynomial obstruction also holds for the two distributions in
[the pair theorem](distances.md#3-optimal-typical-exception-allocation),
with a possibly smaller positive exponent. In particular, except
for $O(N^{1-\eta'})$ unit $x\in[N,2N)$, a nonempty loop at $x$
with at most $\rho\log_2 x$ exceptions has length greater than
$N^{\eta'}$.

Indeed first use the present theorem on the target at a slightly
larger subcritical rate to absorb any constant changes of bit
length. This applies also on the affine families, since their
targets are injectively parametrized and their permitted classes
have fixed positive density. We need only force a visit to a
state $\le N^{\eta/2}$ on a path of length at most $N^{\eta'}$.
For independent pairs the argument using (3) of the pair proof
costs an exceptional fraction
$$
       O\big(N^{2\eta'}(N^{-1}+N^{\eta'-\eta/2})\big),
$$
by counting the choices of the two operation counts. For the
remaining affine classes of that proof, a nonempty word cannot
have the exact limiting ratio. Indeed such counts admit only
finitely many words, each with a fixed additive term, so the
remaining classes exclude all of them. The same linear forms
estimate as there gives a gap $\gg N^{-K\eta'}$ for fixed $K$,
hence minimum state $O(N^{(1+K)\eta'})$, taking $K\eta'<1$ to
absorb an $O(1/N)$ perturbation. Both arguments suffice upon
taking $\eta'$ sufficiently small. From the small state the
remaining suffix violates the present theorem.
