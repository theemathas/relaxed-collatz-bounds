# A covariance estimate when the initial up counts are well separated

This is an adaptation of the numerator-counting argument in
[**cassian_mahler**, rStation 375, §2](https://rstation.ai/problems/collatz/papers/375)
(v1, December 2026). That paper considers ratios of slopes outside
$2^{\mathbb Z}3^{\mathbb Z}$. Here the slopes differ by a power of 3.
A separation assumption allows the argument to be applied away from
potential coalescence, without any occupation estimate near a tie.
We include a proof for this setting.

Let $\delta,K>0$ and $D\ge0$ be fixed. Take a large integer $B$ and
$T=\lfloor B^{4/5}\rfloor$. Consider two ordinary shortcut trajectories
with starting points
$$
             X_0=3^a(x+\omega)+Z_1,\qquad
             Y_0=3^b(x+\omega)+Z_2,
$$
where $x$ supplies fresh unbiased bits, $\omega\in[0,1)$ is fixed,
$a,b$ are nonnegative integers,
$\delta\sqrt B\le b-a\le K\sqrt B$, and $|Z_i|\le B^D$ are fixed
real offsets such that the starting points are integers. One may
take a sufficiently large positive representative for the unread
input. Write $p_j,q_j$ for the up counts through $j$ shortcuts of
the respective trajectories, and $\xi_j,\eta_j$ for the two successive
centered bits at step $j$, so $\xi_j=p_j-p_{j-1}-1/2$, and similarly
for $\eta_j$.

**Lemma.** Uniformly in these data,
$$
 \mathbb E \max_{i\le T}\left|\sum_{j=1}^i \xi_j\eta_j\right|
       \ll_{\delta,K,D} B^{11/20}\sqrt{\ln B}=o(T).             \tag{1}
$$
In particular the same bound holds for the absolute value of
$\mathbb E[(p_T-T/2)(q_T-T/2)]$. Indeed, given the first $j-1$ input
bits, each step $j$ uses a fresh fair bit because the multiplier on
the unread input is odd. This cancels all off-diagonal terms. The
two signs at one step have a common fresh bit up to known sign flips,
so their product is predictable for the joint filtration.

## 1. A bound on the mass of a single carry

Define $h=b-a+q_j-p_j$. After $j$ steps the common argument is
$(x+\omega)/2^j$ with exponents $a+p_j,b+q_j$ respectively. Each
offset follows $Z\mapsto(3^e Z+e)/2$ with a fair bit $e$ (the
current shortcut's up count). Thus the expected absolute value of
each offset increases by at most $1/4$ in one step. The word
numerator for the second trajectory is the integer
$$
             C=2^jY_j-3^{q_j}Y_0 .
$$
It is nonnegative and $C/2^j$ follows the same offset recurrence
started at zero.

Set $j_0=\lceil 20(K+1)\sqrt B\rceil$. At each fixed $j_0\le j\le T$
consider good prefixes, defined by
$$
 |q_j-j/2|,\ |p_j-j/2|\le \delta\sqrt B/8,\qquad
 C/2^j,\ |\text{both current offsets}|\le B^{D+20}.
$$
These are conditions on the first $j$ bits. Their failure probability
is $O(B^{-15})$ by Markov's inequality and the fair binomial tails
$O(\exp(-c_\delta B/T))$. On good prefixes
$\delta\sqrt B/2\le h\le 2K\sqrt B$, $q_j\ge h$ and $2^j\ge 3^h$.

The integer $u=Y_j-3^h X_j$ is fixed by the prefix, and satisfies
$$
                  |u|\le 2 B^{D+20}3^h,\qquad
                  C\equiv 2^j u \pmod{3^h}.                   \tag{2}
$$
The first inequality uses cancellation of the common argument and
the second uses $q_j\ge h$. For fixed $q_j$, the integer $C$ determines
the whole second word. In fact $C$ is a sum of terms $2^i3^{q_j-r}$
for the $r$th 1 at zero-based position $i$. Its least position is
the 2-adic valuation of $C$, and subtracting the corresponding term
recovers the next position, continuing until no ones remain.

For fixed $h,u$, there are at most $1+B^{D+20}2^j/3^h$ choices of
$C$ by (2). Sum over at most $j+1$ choices for $q_j$ and use the
probability $2^{-j}$ of each second word. Thus the probability of
good prefixes with these $h,u$ is
$$
                           \ll B^{D+21}3^{-h}.                \tag{3}
$$

## 2. Blocks with controlled sign correlation

Take $\ell=\lfloor\delta\sqrt B/4\rfloor$. At any fixed time
$j_0\le j\le T-\ell$, specify any pair of words for the next
$\ell$ steps. The words determine $X_j,Y_j$ modulo $2^\ell$,
since successive shortcut parities read the input bits bijectively.
For each good prefix, the conditional probability of the pair is at
most $2^{-\ell}$ and vanishes unless $u$ has the prescribed residue
$Y_j-3^h X_j\bmod 2^\ell$. For each $h$ there are at most
$O(B^{D+20}3^h 2^{-\ell})$ such integers $u$ allowed by (2), using
$3^h\ge 2^\ell$. Multiply by (3) and sum over $O_K(\sqrt B)$ heights.
The unconditional probability of a good prefix followed by this
particular pair is therefore at most
$$
                             O(B^{2D+42}4^{-\ell}).
$$

For two independent uniform words the products $4\xi_j\eta_j$ are
independent fair signs. Thus the number of pairs with absolute sign
sum greater than $H\sqrt{\ell\ln B}$ is at most
$2\cdot 4^\ell B^{-H^2/2}$. Choose $H$ large enough in terms of $D$.
Combining the last two bounds and allowing bad prefixes gives failure
probability $O(B^{-12})$ for this sign-sum test at each block.

Partition the steps after $j_0$ into consecutive full blocks and a
possible final shorter block. Outside probability $O(B^{-11})$, all
full blocks satisfy the sign-sum test. At every partial time, bound
the initial $j_0$ steps and at most one incomplete block by their
lengths. The resulting bound for the maximum in (1) is
$$
             O(j_0+\ell+(T/\ell)\sqrt{\ell\ln B})
                 =O(B^{11/20}\sqrt{\ln B}).
$$
The exceptional contribution to the expectation is at most
$O(T B^{-11})$. This proves the lemma.
