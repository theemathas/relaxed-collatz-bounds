# A formal simultaneous approximation for logarithms of 2 and 3

## Statement and significance

[EntropyLog](../../Bounds/EntropyLog.lean) proves the following effective
bound for natural $a,b,L,v$.
$$
   1\le b\le2^L,\quad v\ge 234L+1500001
      \quad\Longrightarrow\quad
   3^b < 2^v |2^a-3^b|.
$$
For $b<a\le2b$, it also proves
$$
      |b\log3-a\log2|\,2^{234L+1500000}>1.
$$
The Lean declarations are `Bounds.Entropy.Logs.bound` and `Logs.log_bound`.
The conventional irrationality-measure terminology refers to the
lower bound obtained after dividing the second inequality by
$b\log2$. Choosing $L=\lceil\log_2 b\rceil$ gives a bound of order
$b^{-235}$ on the approximation error of $a/b$ to $\log_2 3$.
The constants are deliberately loose. This supplies the type of
estimate used for the pair improvement in
[lists.md](lists.md#2-counting-the-results-of-a-single-cancellation).
The general list argument remains separate. The result here strengthens
the [squared logarithmic bit bound](arch.md) and uses an independent
proof. No claim to a competitive irrationality measure is intended.

## Rational function

For odd $n$ use one antiderivative $F$ on $(0,\infty)$ with
$$
   F'(x)=R(x)^n/x,\qquad
   R(x)=\frac{(x-2)^4(x-3)^5(x-4)^3}{x^5}.
$$

The powers in this expression serve two purposes. The numerator
has constant term $\pm 12^5$, and $\sup_{[2,4]} |R| < 2^{-13}$.
For the latter,
$$
 |R(x)|=(1-(x-3)^2)^3 |x-3|^5\frac{x-2}{x^5}
    \le\frac3{128}\frac{16}{3125}\le 2^{-13}.
$$
The first two factors, squared, are $(1-y)^6 y^5$ with $y=(x-3)^2$.
They attain their maximum at $5/11$ by weighted AM-GM. The remaining
factor is bounded using
$$
 16x^5-3125(x-2)=(2x-5)^2(4x^3+20x^2+75x+250).
$$
Also $R\ge0$ on $[2,3]$, $R\le0$ on $[3,4]$ and
$R\le-2^{-24}$ on $[13/4,7/2]$. By the mean value theorem, for
$U=F(3)-F(2)$ and $V=F(3)-F(4)$,
$$
    0\le U\le 2^{-13n},\qquad
    2^{-24n-4}\le V\le 2^{-13n}.
$$
See [EntropyLogShape](../../Bounds/EntropyLogShape.lean) and
[EntropyLogMean](../../Bounds/EntropyLogMean.lean).

Write $P(x)=x^{5n}R(x)^n=\sum c_i x^i$ with integer coefficients.
The polynomial $12^{-5n}P(12x)$ is also integral by factoring the
three binomials. Thus when $i<5n$, the integer $c_i$ is divisible
by $12^{5n-i}$. Put $c=c_{5n}$. For any positive common multiple $D$
of $1,\ldots,7n$, termwise antidifferentiation gives
$$
 D(F(k)-c\log k)\in\mathbb Z\qquad(k=2,3,4),
 \qquad |c|\le\sum|c_i|\le2^{27n}.
$$
Use zero constant of integration, as in
[EntropyLogPrimitive](../../Bounds/EntropyLogPrimitive.lean).
[EntropyLogExpand](../../Bounds/EntropyLogExpand.lean) keeps terms
separate even when degrees coincide.

## Denominator

[EntropyLogDen](../../Bounds/EntropyLogDen.lean) constructs $D_r$
divisible by every integer from $1$ through $r$, with
$D_r^{11}\le2^{20r+66000}$. For $r\le600$, use $r!$.
Otherwise set $s=\lceil r/6\rceil$ and use
$$
 D_r=D_s\binom{6s}{3s}\binom{3s}s.
$$
The product of the two binomial coefficients is at most $2^{9s}$,
which proves the displayed bound by induction since
$119s\le20r$. For every prime power $s<q\le6s$, there is a carry
at $q$ in at least one of $3s+3s$ and $s+2s$. This follows by
partitioning at $3s/2,2s,3s$. Kummer's carry formula thus gives
all required factors for the step from $s$ to $r$.

## Final combination

Choose
$$
 m=2\lfloor L/6\rfloor+2003,\quad n=11m,\quad D=D_{7n}\le2^{140m+6000}.
$$
For $b<a\le2b$, put $A=2b-a\ge0$ and $B=a-b\ge1$. Then
$$
  2^{-24n-4}\le D(AU+BV)\le1/4,\qquad
  D(AU+BV)=Dc(b\log3-a\log2)+z,\quad z\in\mathbb Z.
$$
The upper estimate uses $A+B=b\le2^L$ and $3m\ge L+6002$.
For $v\ge234L+1500000$ we have $v\ge701m+6005$.
If $|b\log3-a\log2|\le2^{-v}$ the logarithmic term on the right
has magnitude at most $2^{-24n-5}$, which would place $z$ strictly
between zero and one. This is
[EntropyLogConclude](../../Bounds/EntropyLogConclude.lean).
Finally, $\log t\le t-1$ converts the linear form bound to the
claimed relative power gap at a loss of one bit. The ranges $a\le b$
and $a\ge2b$ allow direct comparison.

Both main declarations have been checked using Lean 4.28.0.
Their axiom audits report only propext, Classical.choice and Quot.sound.

