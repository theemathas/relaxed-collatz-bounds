# Ordinary visits in ternary progressions

These are Lean results, separate from the broader
[earlier manuscript](ordinary-progressions.md). The hypotheses on
the ternary modulus and the form of the error are different.

## Uniform comparison

Let $p(N,C,z)$ be the fraction of $0\le x<N$ for which the ordinary
orbit of $2x+1$ fails to visit $[1,2^z]$ during times
$[\ln N/10,C\ln N]$. Let $p_{e,a}(N,C,z)$ be the analogous fraction
for $2(3^e x+a)+1$, using $\ln(3^e N)$ in the window.
[Progress.uniform](../../Bounds/ProgressGap.lean) says for every
natural $A$ there are $B,K>0$ such that for all sufficiently large
$N$, if $0\le a<3^e$ and $Be\le r=\lfloor(\log_2 N)/1000\rfloor$,
then for all real $C$ and natural $z$
$$
          p_{e,a}(N,C,z)\le p(3^e N,C,z)+K/r^A .
$$
The fraction of prescribed digits may need to decrease with the
error exponent.

Use the [complete odd blocks](../audit/ordinary-lean.md) with $r$
ups. At $b$ halvings the orbit identity gives
$$
          2^b y=3^r(2(3^e x+a)+1)+v(w).
$$
Hence modulo $3^{e+r}$ the terminal residue differs from
$v(w)/2^b$ by the same shift $3^r(2a+1)/2^b$ for every word.
Conversely, for a representative $y$ in the selected complete
blocks this shift forces exactly the requested starting class.
[Residue selection](../../Bounds/ProgressResidue.lean) and
[injectivity](../../Bounds/ProgressMass.lean) give the integer count.

Test each residue by its normalized count of successful continuations
in those blocks. The [extra precision theorem](extra.md) bounds the
loss from using the selected shift instead of averaging over all
high $e$ digits. The latter gives valid complete blocks at scale
$3^e N$, with every witness later than the comparison word, since
$b<3r$. The missed mass on that side is bounded by the ambient
failure fraction. Sum the errors over $b$ using one extra inverse
power in the Fourier estimate, and use the clock concentration and
floor bounds as before.

## Square-root tolerance

There are absolute $B,U\ge1$ and $c,K>0$ with the following property.
Take natural $N,e,j,z$ and real $u\ge U$ such that
$B(e+1)\le\ln N$, $0\le j\le 2\cdot3^e$. Put $L=\ln(3^e N)$.
Outside at most
$$
                  NK(e^{-cz}+e^{-u}+1/\ln N)
$$
values $0\le x<N$, the ordinary trajectory of $3^e x+j$ visits a
value at most $2^z$ within
$$
                  \frac{3L}{\ln(4/3)} +10^{14}\sqrt{uL}
$$
single operations. See [Progress.strong](../../Bounds/ProgressOrdinary.lean)
and [the statement](../../Bounds/ProgressInterface.lean). The
coefficient on the tolerance is deliberately generous.

Use the refined ambient [clock estimate](../../Bounds/LadderClockOdd.lean)
with the uniform comparison at $A=1$. The
[reduction to odd states](../../Bounds/EntropyProgressLaw.lean)
handles larger offsets and initial powers of two. These theorems use
only propositional extensionality, choice and quotient soundness.
They do not depend on a relaxed reachability certificate.
