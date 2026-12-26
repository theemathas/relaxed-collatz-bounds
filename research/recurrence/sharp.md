# An exact obstruction at 17895

This computer-assisted calculation is independent of upstream results.
Let $a$ be the number of $U$ steps and $b$ the number of halvings.

**Claim.** Every path from $17895$ to 1 has $b<2a$. The shortest
length is **110**, achieved by $a=37$, $b=73$. Thus the proposed
density-one coefficient $3/\ln(4/3)$ does not work as an all-input
bound with zero additive term, since $17895^3<(4/3)^{110}$.
This single case says nothing against an asymptotic or density-one
bound. It disproves $m_q=4^q$ for all $q$ in [the extremal problem](safety.md).

## Proof

Set $n=17895$. Suppose a path with $b\ge2a$ exists, and take a shortest
such path. It has no repeated vertex. A closed subpath with counts $i,j$
satisfies $2^j\le4^i$ since $U(x)\le4x$ for positive $x$, so deleting
it would preserve $b-2a\ge0$. The inputs of the $U$ steps are therefore
distinct integers $\ge2$. Taking the product of their growth factors,
$$
 4^a\le2^b\le P(a)=n\prod_{k=2}^{a+1}(3+1/k).
$$
The ratio $P(a)/4^a$ decreases and $P(38)<4^{38}$. Hence $a\le37$.
Also $P(37)<2^{75}$ gives $b\le74$ and total length $\le111$.

Append copies of $UDD$ at 1 to bring the length to one of
$109,110,111$, preserving $b-2a\ge0$. In particular the total number
of ups after padding is still at most 37.

For each of those three lengths $T$, split after step 45.
[sharp.cpp](sharp.cpp) computes the vertices reachable in 45 forward
steps from $n$ and in $T-45$ reverse steps from 1, separately for each
up count at most 37. Forward moves are $x\mapsto3x+1$ and halving on even
$x$. Reverse moves are doubling and $x\mapsto(x-1)/3$ for $x\ge4$
congruent to 1 mod 3. At each layer and up count the program merges the
two sorted streams of possible images, removing duplicates. An empty
stream for the up move is used at up count zero. Induction on the layer
gives exact sets, subject to one safe pruning rule. A forward vertex at
time $t$ exceeding $2^{111-t}$ cannot reach 1 in time since each step
at most halves the input. The program finds no common vertex where the
combined up count $a$ satisfies $3a\le T$. This contradicts $b\ge2a$.

All vertex arithmetic is unsigned 128-bit. A forward vertex (including
candidates before pruning) is at most $4^{37}n<2^{89}$. Reverse vertices
are at most $2^{66}$. No value can reach the sentinel $2^{120}$.
Only small integers are used as layer and up count indices.

Now for **any** path to 1 we have $3^a n\le 2^b\le 2^{2a-1}$.
Since $3^{36}n>2^{71}$ and $4/3>1$, this forces $a\ge37$.
Then $3^{37} n>2^{72}$ gives $b\ge73$. The word in [sharp.py](sharp.py)
achieves these counts. That script also verifies the small arithmetic
inequalities used here and $n(7/8)^{74}<1$.

## Reproduction

From the repository root with Python 3 (assertions enabled), GNU
C++17 and a few GiB of available memory, run

~~~sh
mkdir -p scratch/recurrence
python3 -B research/recurrence/sharp.py
g++ -O3 -std=c++17 -Wall -Wextra research/recurrence/sharp.cpp -o scratch/recurrence/sharp
scratch/recurrence/sharp
~~~

Expected output, counting a vertex separately at each possible up count,

~~~text
Arithmetic and (37,73) witness passed
Forward 45 29360624
Backward 64 17544026
Backward 65 22676378
Backward 66 29309881
No qualifying intersection
~~~

The original exploratory run used a split at 46. It also found no
qualifying intersection. To find more candidates, start a reverse
search at 1 with score 0, add 1 for each doubling and subtract 2
for each reversed up move. Cap vertices at a chosen bound and revisit
a vertex only when its best score improves. This gives lower bounds
on attainable scores. A negative best score in a capped search is
insufficient to exclude higher scores obtained via larger vertices,
hence the separate proof above.
