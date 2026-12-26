# A larger lower entropy constant on the ternary side

In the notation of [entropy.md](entropy.md), the simultaneous
lower limit in (1) at $p=3$ is at least
$$
                           1/\ln(3/2).
$$
This improves the constant from the direct triangular construction.
The improvement uses the additive loss in the reverse process even
at its most favorable ordering, and a single extra denominator bit.
There is no matching upper constant here.

## Reverse words on dyadic rationals

Use the reverse moves $x\mapsto2x$ and $x\mapsto(x-1)/3$ on
dyadic rationals prime to three, the latter only when the output
is again dyadic and prime to three. No positivity condition is
included in this model. If the initial value is $z$ and a word
uses $a$ inverse ups and $b$ doublings then the output is at most
$$
               \frac{2^b z}{3^a}-\frac{1-3^{-a}}2.             \tag{1}
$$
Indeed each inverse up subtracts $1/3$ and a later doubling can
only increase its contribution to the loss. A word with at most
$a$ inverse ups from $z$ has the same legality from any dyadic
rational congruent to $z$ modulo $3^{a+1}$. This follows by
tracking the input difference through each step.

At an update position $a$ we will have an old dyadic rational
$z>0$ such that all reverse words stay positive, and all those
with at least $a$ inverse ups have integral outputs as well.
This holds for $z=1$ and any $a$ since $0$ is excluded.
Define
$$
        c_a=\frac{3-3^{-a}}2,\qquad
        q=\left\lceil\log_2(c_a3^a/z)\right\rceil .
$$
We use only $a$ large enough that $q\ge0$. From (1) every
word with exactly $a$ inverse ups has $b\ge q$. Try the update
$$
                       z'=z+3^{a+1}/2^{q+1}.                   \tag{2}
$$
Through the $a$th inverse up all new outputs are positive
since old ones are and the slope is positive. At that horizon,
a trajectory using $b\ge q+1$ doublings already has a positive
integral unit as output. Every continuation then keeps this
property.

In the remaining case $b=q$ the old output is either 1 or 2.
Indeed $2^q z/3^a<2c_a$ by the ceiling and (1) puts the
output strictly below $1+c_a<3$. Thus the new output is
$5/2$ or $7/2$. Doubling either gives a positive integral unit.
At $7/2$ an immediate inverse up is forbidden by the residue
modulo three. At $5/2$ it gives $1/2$, which in turn must
double before the next inverse up. In all cases **every**
continuation stays positive and by $a+2$ inverse ups it is
integral. This proves the induction hypothesis for any next
update position at least $a+2$.

## Counting

Fix a sufficiently small $\xi>0$. The factor at an update is
$$
    \frac{z'}{z}=1+\frac{3}{2c_a}\,
                 2^{\log_2(c_a3^a/z)-q}.
$$
As $a\to\infty$, fractional parts of $\log_2(c_a3^a/z)$
lying in a suitable fixed open interval just to the right of
zero yield factors at most $3/2+\xi$. Until an update is made
$z$ is constant. These phases are uniformly close for large
$a$ to the irrational rotation
$a\log_2 3+\log_2((3/2)/z)$. A slightly smaller open interval
has bounded hitting gaps for every starting phase, by density
and compactness.

Start with $z=1$ and leave a fixed initial delay ensuring these
estimates. The exponent $q$ remains nonnegative since subsequent
updates multiply $z$ by less than 2 and each position advances
$a$ by at least one. For small $t>0$ put
$$
             m=\left\lceil\frac{\log_3(3/2+\xi)}t\right\rceil .
$$
In each successive block of $m$ positions choose one update
in its middle half with growth at most $3/2+\xi$. There are
at least $c_\xi m$ choices, and successive choices have
spacing at least two. Codes differing first at position $a$
give a difference of valuation exactly $a+1$ by (2).
The increasing list of dyadic approximations converges to a
ternary unit in the $3$-adic metric.

For any horizon $k$ take the approximation after all updates
at positions $a<k$. Its residue agrees with the limit modulo
$3^{k+1}$. Through $k$ inverse ups every reverse path from
the approximation is positive. In fact its endpoint is at
least $1/2$ by the induction, so (1) gives
$$
            h_{3,k}\le \log_3 z+\log_3 2,
$$
writing $z$ for the approximation in question. After omitting
the first few positions, each approximation is multiplied at
most once per block. Consequently every limit has
$\limsup_k h_{3,k}/k\le t$. For the finite count, make updates
only in complete blocks ending at least two positions before
$k$, so the endpoint at $k$ is integral and
$h_{3,k}\le\log_3 z\le tk$ exactly.

There are at least $(c_\xi m)^{k/m-O_\xi(1)}$ finite
residues, and the measure making each successive choice
uniform gives mass at most $(c_\xi m)^{-k/m+O_\xi(1)}$ to
any cylinder of precision $k+1$. As in the original argument,
this gives lower bound $\log_3(c_\xi m)/m$ on both finite
rates and both dimensions. Divide by $t\ln(1/t)$ and take
the lower limit as $t\downarrow0$, then let $\xi\downarrow0$.

## A limitation shared by the two constructions

Here is a precise sense in which the factors $4/3$ and $3/2$
cannot be improved **using only the elementary upper estimates
on the old outputs**. This is not a claim of sharp entropy.
A better construction may exploit the actual set of attainable
old outputs, or need not preserve positivity on signed lifts.

For the binary construction, work with magnitudes and operations
$y\mapsto3y-1$ and exact halving, the latter allowed on an even
numerator. At a proposed update of $d>0$ after $b$ halvings,
suppose $d\le2^b$. Test the update against all hypothetical
positive integral outputs $y$ prime to three, through any number
$a\ge0$ of ups and $b$ halvings, satisfying
$$
                          y\le d\,3^a/2^b .
$$
Require that adding the translated increment to every such
$y$ gives a state from which all continuations stay positive.
Then any increment $\delta=2^b u/3^s>0$ with $u,s$ nonnegative
integers must have $\delta\ge d/3$.

Indeed suppose $\delta<d/3$. Take the smallest power $2^l>u$
with $2^l\equiv u\bmod 3$, first cancelling any factors of
three in $u$ against the denominator. Then $2^l\le4u$.
Write $2^l-u=3^t y$ with $3\nmid y$. We have
$$
                  3^t y\le3u<d\,3^s/2^b\le3^s .
$$
Consequently $a=s-t\ge0$ works in the test and $t\ge1$.
The translated output is $y+u/3^t=2^l/3^t$.
Take $l$ halvings followed by an up to reach a nonpositive
value, contradicting the test.

For the ternary construction at horizon $a$, let $0<z\le3^a$.
Test an increment $\delta=3^{a+1}u/2^s>0$ with $u,s$ nonnegative
integers against all hypothetical positive integral units $y$
through $a$ inverse ups and any $b\ge0$ doublings, satisfying
(1). Again require positivity under every continuation from the
translated output. Then $\delta\ge z/2$.

Suppose instead $\delta<z/2$. Cancel powers of two, so $u$ is
odd. Choose the smallest power $3^k>3u$ and write
$$
                    3^k-3u=2^{t-1}(2y+1)
$$
with $2y+1$ odd. Here $t\ge2$ and $2y+1$ is a multiple of three,
so $y$ is a positive unit. Also
$$
  3\cdot2^{t-1}\le 3^k-3u\le 6u< z\,2^s/3^a\le2^s .
$$
Thus $b=s-t\ge0$ and
$y+1/2=(3^k-3u)/2^t<z\,2^b/3^a$, stronger than (1).
The translated value $y+3u/2^t$ is $3^k/2^t-1/2$.
Each inverse up lowers the exponent of three by one and
all exponents at least one give units. If $t\ge3$ this
already reaches a negative value at exponent one.
If $t=2$ take one more inverse up to reach $-1/4$, also
a unit. This contradicts the ternary test.
