# Two recurrence experiments

These are finite samples only. Reproduce with assertions enabled,
using a compiler supporting unsigned 128-bit integers.

~~~sh
mkdir -p scratch/recurrence
g++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined \
    research/recurrence/experiment.cpp -o scratch/recurrence/experiment
scratch/recurrence/experiment
~~~

The run used roughly 12 seconds and under 300 MiB of array storage.
[experiment.cpp](experiment.cpp) has no search randomness.

## One digit

For every odd integer $1<n<2^{28}$ compute the sum of valuations
in [Section 8 of the draft](../initial/Proof.md) by dynamic programming.
The state $X$ changes to $3^p(X+1)/2^k$ with $k=v_2(X+1)$ and
$3^p$ the largest power of 3 not exceeding $2^{k-1}$. Thus
the next state is odd and at most $(X+1)/2<X$. The sum from 1
is zero. All products giving the next state are bounded by
$2^{28}$ and the 16-bit storage is assertion checked.

The table reports, for each bit length, the largest sum and the
first input at that maximum. In particular the 28-bit maximum is
78 at 264821245, implying **at least 79 halvings** from that input
on every relaxed path to 1. The sample cannot settle linear growth.

## Bounded-digit envelope

Compute the [envelope](envelope.md) for **every** residue modulo
$2^b$ through $b=23$. Use
$$
 \Delta_b=2D_b-1,\quad q_b=\text{fewest ups realizing }D_b,\quad
 A_b=\text{fewest ups realizing any path through }b\text{ halvings}.
$$
Initially $\Delta_0=1,\ q_0=A_0=0$. Consider $m$ ups before the
first halving. Necessarily $m\equiv n\bmod 2$, and $m\le b$
suffices. For $A_b$ the ordinary policy gives this upper bound
on the total, and for $D_b$ use the run bound in
[Section 1 of the envelope proof](envelope.md#1-the-envelope-and-its-exact-arithmetic-test).
The next residue $y$ is given by
$$
 y=\frac{3^m n+(3^m-1)/2}{2}\pmod{2^{b-1}}.
$$
Adding two to $m$ replaces $y$ by $9y+2$. For each $m$,
the candidate envelope value in $\Delta$ coordinates is
$$
                \frac{2\Delta_{b-1}(y)+1}{3^m},
$$
by the affine formula for $C+R$. Maximize this quantity and
break ties by least $m+q_{b-1}(y)$, and separately minimize
$m+A_{b-1}(y)$. This computes all three data exactly.

Store $\Delta_b$ as numerator over $3^{q_b}$. The code checks
$q_b\le b$ at every entry before use at the next level and also
checks the numerator fits. At level $b$, candidate exponent before
the check is at most $2b-1$. The scaled comparisons are at most
$2^{b+1}3^{2b}$ since $D_b\le2^b$, so unsigned 128-bit arithmetic
suffices through $b=23$, including the table of powers. Residue
updates fit unsigned 32-bit integers.

The lag column measures $q_b-A_b$. The table reports its maximum
and first attaining residue (zero if no positive lag), and the counts
at lag 1 and 2. Thus the two optimization problems need not share an
optimizer. The first failure occurs at $b=8$, residue $254$. In this
sample there are no failures at $20\le b\le23$.

Call a residue a skip if $D_{b-1}<D_b$ but $2^b\mid n+D_{b-1}$
in the odd-denominator sense. This tests the possibility of ending a
constant run before its exact valuation. For the previous entry with
numerator $u$ and exponent $q$ the congruence check is
$2^{b+1}\mid (2n+1)3^q+u$. The last two columns give the count
and first example, or zero if none. Skips exist already at $b=12$,
so using exact valuations unconditionally, including on short runs,
would be incorrect.

## Observed output

~~~text
bits  maxcost  first
2 2 3
3 5 7
4 6 13
5 9 31
6 13 63
7 14 125
8 18 223
9 21 511
10 22 1021
11 23 2041
12 28 2815
13 31 6463
14 32 12925
15 36 26687
16 40 47935
17 41 94887
18 44 235839
19 50 524287
20 51 1048573
21 55 1864127
22 57 2485503
23 63 6799359
24 64 13433343
25 70 27930367
26 71 55860733
27 77 132410623
28 78 264821245
bits  maxlag  first  #lag1  #lag2  #skips  firstskip
1 0 0 0 0 0 0
2 0 0 0 0 0 0
3 0 0 0 0 0 0
4 0 0 0 0 0 0
5 0 0 0 0 0 0
6 0 0 0 0 0 0
7 0 0 0 0 0 0
8 1 254 2 0 0 0
9 2 510 2 2 0 0
10 1 254 4 0 0 0
11 2 511 4 2 0 0
12 1 511 4 0 2 2559
13 2 511 0 2 0 0
14 1 511 4 0 2 8703
15 1 16895 2 0 0 0
16 1 8959 4 0 0 0
17 1 17918 2 0 0 0
18 0 0 0 0 0 0
19 1 311807 2 0 0 0
20 0 0 0 0 0 0
21 0 0 0 0 0 0
22 0 0 0 0 0 0
23 0 0 0 0 0 0
~~~

