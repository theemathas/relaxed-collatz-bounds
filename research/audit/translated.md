# Two-sided deviations uniformly over translated intervals

**Additional theorem.** The rate in [the proof for a moving barrier](rate.md) has a local analogue. It applies in both directions, also for the shortcut map, and in intervals arbitrarily far from the origin.

Let $Y\ge X+1$ be integers. Put $L=\ln X$, take $z>0$, and for $x\in[Y-X,Y)$ let $J_\sigma$ be the first time the orbit visits
$$
 [1,y_*],\qquad y_*=Y e^{z-L}.
$$
Here $\sigma=1$ gives ordinary Collatz and $\sigma=0$ combines each odd step with its next halving. Give $J_\sigma$ value $+\infty$ if there is no visit. Write
$$
 \lambda=\ln(4/3),\qquad
 g_\sigma=\ln3+\sigma\ln2,\qquad
 h_0=(2+\sigma)(L-z)/\lambda.
$$
For real $s>0$ set $\Delta=\lambda s/g_\sigma$ and $I=\lambda\Delta^2/(4L)$. Assume as $X\to\infty$ that
$$
 I\to\infty,\qquad I+\ln L=o(z),\qquad z=o(L).                 \tag{1}
$$
Choose $x$ uniformly from this interval, optionally restricting to **any fixed class modulo a fixed power of 3**. Then, uniformly in $Y$,
$$
 \ln\Pr(J_\sigma\ge h_0+s)\sim -I,\qquad
 \ln\Pr(J_\sigma\le h_0-s)\sim -I.                             \tag{2}
$$
Strict versions hold as well by a unit shift of the deadline. In particular the result applies simultaneously to the upper and lower extremes over translated intervals, with the same exponential rate.

For context, [rStation 424](https://rstation.ai/problems/collatz/papers/424) proves the sharp rate for the **minimum over translations** in the late shortcut case with $z=\epsilon L$, deadline $2L/\lambda$, $\epsilon\to0$ and $\epsilon^2L\to\infty$. The lower count here uses that paper's reusable-block idea. We include a deduction of the required input from Tao's estimate. The new comparison to check against prior work is the matching bound for every translation, along with (1)'s range of deadlines. We have not established priority. See also [rStation 191](https://rstation.ai/problems/collatz/papers/191), on joint passage tails at a fixed power and the role of interval length.

Use the notation of [rate.md](rate.md), in particular $a$ ups, $b$ halvings,
$$
 W=b\ln2-a\ln3,\qquad
 (2+\sigma)W-\lambda(b+\sigma a)=g_\sigma (b-2a).               \tag{3}
$$

## 1. Upper bounds when $\ln L=o(I)$

### Translated stages

First use odd inputs. Uniform residue tests concerning arbitrary shortcut trajectories include the situation of a fixed initial odd bit at most at cost a factor two. In the stages of [rate.md, §3](rate.md#3-control-of-disjoint-intervals-in-a-true-orbit), stop at the first log-ratio crossing
$$
 W\ge L-z+2
$$
in place of stopping by state size. At a stage start which is a ratio record $R=e^W$ use $u=\ln(X/R)$ as the available log length, putting $h=\lfloor u/(2\ln2)\rfloor$ and ending the stage at log-ratio gain $\lambda h/4$ unless the final crossing happens first. Here $u\ge z-2$ at active starts. At a final crossing the state is below $y_*$, since it is at most $Y e^{-W}+O(L)$ and $y_*\ge e^z$. This last bound uses $O(L)$ halving counts, also true deterministically if the crossing is being tested only up to the deadlines in (2).

The conclusions of that section with $U=I$ hold with $\ln w$ in its scale estimates replaced by $u$. On successful stages the decrease of $u$ is at least $\lambda h/4$, hence geometric. For fixed cumulative counts the possible current states lie in an interval of length at most $X/R+O(L)$, with $O(LR)$ preimages each by the affine offset bound at records. This interval can be covered by complete periods of $2^h$ at a bounded cost in length since $X/R=e^u\gg L$ and $2^h\le e^{u/2}$. Thus the probability bounds in the stage argument are unchanged up to absolute factors. They do not depend on $Y$.

For later use take $r=\lfloor L/I\rfloor\to\infty$. We can use the following stronger form of (8) there. Outside probability $O(e^{-10I})$, on any prefix where all record log ratios are below $(1-\eta)L$ for fixed $\eta>0$, every collection of $m$ disjoint nonempty shortcut intervals satisfies
$$
 \sum_{i=1}^m (b_i-2a_i)^2/b_i\le C_\eta(I+m\ln r).             \tag{4}
$$
Indeed in a stage there are at most $\exp(O(m\ln(eC L/m)))$ lists of $m$ intervals and counts by weak compositions of the lengths, gaps and up counts. Since $L\asymp Ir$ and $m\ln(e I/m)\le I$, this costs $\exp(O(I+m\ln r))$. Choose the constant in the fair-bit tail estimate accordingly. Subdivision at stage boundaries gives (4) since a prefix as stated meets only $O_\eta(1)$ stages. The bound for a single contiguous interval across any number of stages is still $|b-2a|\ll\sqrt{L I}$ as there, or $O(\sqrt{\eta L I})$ when the intersected stages start with $u\le C\eta L$.

### Extracting a record

For the late event use deadline $h_0+s-1$, denoted by $h'$, and consider
$$
 k=\left\lfloor\frac{h'\ln2-L+z-3}{g_\sigma}\right\rfloor,
 \qquad b_*=\lfloor h'\rfloor-\sigma k.
$$
If the total through $k$ Syracuse steps is at least $b_*$ halvings then the $b_*$-th halving by this deadline forces a crossing, exactly as in [rate.md, §4](rate.md#4-an-upper-bound-on-delayed-starts). So $b<b_*$ through $k$ Syracuse steps and $2k-b\ge\Delta-O(1)$ by (3).

For the early event discard starts $x<Y e^{-10I}$. Their fraction is $O(e^{-10I})$, since there are none unless $Y\le 2X$ for large $X$. A visit by $h_0-s$ forces a log-ratio crossing at $L-z-10I$ or higher by this deadline. At the first such crossing the counts satisfy $b-2a\ge\Delta-O(I)$ by (3). This point lies before the end of the procedure for the higher threshold.

In either case consider the earlier $k_0=\lfloor(1-\eta)L/\lambda\rfloor$ Syracuse steps. They do lie earlier, since the early crossing also requires $a\sim L/\lambda$ by $W=\lambda a+O(\sqrt{LI})$. Their log ratio is $(1-\eta)L+o(L)$ and all their prefix gains are at most this bound. The containing stage began with $u\le3\eta L$ for large $L$ because the gain through any stage is at most $u/2$. Subsequent discrepancy $|b-2a|$ until the point considered in either event is $O(\sqrt{\eta LI})$. As in the record extraction of the rate proof, move back to the largest ratio through $k_0$, losing at most $O_\eta(I)=o(\Delta)$ by (4). Thus for fixed arbitrarily small $\xi>0$ and small enough fixed $\eta>0$, a record at a whole Syracuse step with counts $a,b$ has
$$
 a\le L/\lambda,\qquad
 b-2a\le-(1-\xi)\Delta\ \text{(late)},\quad\text{or}\quad
 b-2a\ge (1-\xi)\Delta\ \text{(early)}.                        \tag{5}
$$
Inequality (4) holds across this prefix, with adjusted constant.

### Transfer at slowly growing block lengths

We detail the changes to [rate.md, §§2,4](rate.md#2-a-transfer-estimate-at-small-exponential-tilt) to allow arbitrary $r\to\infty$, including $r$ below any fixed positive power of $L$.

1. Replace $L$ by $r$ in the block tests and local transfer bounds there. In particular $V\le r^{C_0}$ for a normal block, the total deviation cutoff is $D_0\sqrt{r\ln r}$, and all three errors in the telescoping argument can be made $O(r^{-A+C_0+4}M_j)$. The joint mixing (3) there costs arbitrary inverse powers of $r$ directly. For an unrestricted number $j$ of blocks, the first bound of (5) there becomes
   $$
    \|\mathcal A_j1\|_\infty\le r^{C_0+4}\exp(j/r).
   $$
   Indeed the proof gives $M_j\le r^{C_0+3}+r^{-2}\sum_{i<j} M_i$, for large $r$ after the fixed initial lengths, so induction gives the asserted bound.
2. In the record partition use (4) and replace $\ln L$ by $\ln r$ throughout the interruption counts. One change is needed for the test of a long prefix with $V>r^{C_0}$. Since $V$ sums the successive reversed prefix slopes divided by 3, some reverse prefix of length $a'$ has
   $$
    \ln\omega\ge (C_0/2)\ln r - 0.01a'.
   $$
   Otherwise the geometric series gives $V\ll r^{C_0/2}$. Thus its $b'$ obeys $b'\gg C_0\ln r$ and $a'/b'\ge\ln2/(\ln3+0.01)>1/2$, as needed for the disjoint interval argument. The number of boundaries with full offset above $r^{C_0}$ is $O(I/\ln r)$. The last boundary, at the record, only has $V\le O(L)$, so we declare it clean separately. The last omitted part alone may use that weaker bound.
3. With $C_0$ sufficiently large in terms of (4), take any small fixed $\beta>0$ and then large $K,D_0$ as there. The number of omitted parts is at most $\beta I/\ln r$. The omitted individual blocks, including the partial one, number $O(I/\ln r)$. Thus their up count is $O(L/\ln r)=o(L)$ and (4) gives total discrepancy $o(\Delta)$ by Cauchy–Schwarz. In the omitted parts **fix their halving counts individually**. Their fair transfers have norm $O(r^{C_0})$ by (4) of the rate proof, using $O(L)$ for a possible last part. For $p$ total parts the descriptions of cut positions, types and omitted totals cost $\exp(O(p\ln(eC L/p)))$ by weak compositions. Since $p\le2\beta I/\ln r+1$, this is at most $\exp(O(\beta I)+o(I))$ with the implied constant independent of $\beta$. Indeed the part $\ln r$ costs $O(\beta I)$ and $p\ln(eC I/p)=o(I)$ since $p=o(I)$.

Now use $t=\mp\lambda\Delta/(2L)$ on the retained parts for the late and early cases respectively. As for (9)–(10) in the rate proof, (5) and the omitted discrepancy give a likelihood factor at most $\exp(-(1-2\xi-o(1))I)$. The transfer norms cost $\exp(O(C_0\beta I)+o(I))$, since the total number of blocks is $O(I)$, and $\ln L=o(I)$ absorbs the one terminal loss. For fixed cumulative counts the number of endpoints is $O(X/R)$ by the translated length bound above, canceling the factor $R$ from the inverse count. The polynomial in $L$ for the counts is harmless. Take $\beta$ small after $C_0$, then let $\xi$ tend to zero. This proves both upper bounds in this range.

## 2. Upper bounds when $I=O(\ln L)$

Take first odd inputs and fix $D$ arbitrarily large. Use [the coupling](coupling.md) with even $d\asymp L^{1/4}$, basing the scale on the **length** of the interval. We justify this change. In the lift of [resampling.md, §2](resampling.md#2-an-integer-lift-on-one-dyadic-interval), replace the test on the real starting point by membership in $[Y-X,Y)$. The mass normalization for odd starts is still $2/X+O(1/X^2)$. All errors are unchanged since the interval length, the spacing and the size of the shift give the same bounds in any location. One may intersect also with positive terminal values, as the real window already implies positivity. This allows nonnegative real lower endpoints. At each coupling transition both $X$ and $Y$ scale by $3^d/2^b$ for the sampled block total $b$, so $Y/X$ is unchanged.

Stop at the first grid point $qd$ with iid log ratio $W_{qd}\ge L-z-400d$. The proof of (1), (5) and (6) in the coupling note works through this earlier cutoff, leaving the fresh interval of length $X_q$ with $\ln X_q\in[z+399d,z+400d]$. On the matching event $B_{id}=S_{id}$ through $q$ and the actual and fresh orbits match from $(q+9)d$ and $9d$ respectively. All comparison errors here and below may be made $O_D(L^{-D})$. Discard original inputs below $Y e^{-d}$ and fresh inputs below their upper endpoint times $e^{-d}$ at negligible probability. The first $9d$ fresh iterates have at most $30d$ halvings except with exponentially small probability in $d$ by the translated lift. Thus no hit occurs before the common state. Indeed the original log ratios up to block $q$ are at most $L-z-399d+3d\ln 2$ by the good block bounds. During the following nine blocks there are at most $30d$ more halvings by the matching, which still leaves the height above $y_*$. The same holds for the fresh prefix since $y_*$ equals the fresh upper endpoint times $e^z/X_q$.

The fresh orbit hits $[1,y_*]$ in $O(d)$ steps with the same probability guarantee. Use translated stages as in §1 with $\ln X_q$ in place of $L$, stopping at log ratio $\ln X_q-z+2=O(d)$ and capping the number of shortcut steps tested per stage at $d$. A fair-bit tail bound gives gain at least $\lambda h/4$ through each test of $h$ bits except at probability $\exp(-c'h)$, and $h\gg\min(d,z)\gg\ln L$ with the ratio to $\ln L$ tending to infinity. Record preimages cost only a polynomial in $L$. Successful stages cost $O(d)$ together by summing their gains and allowing one final stage of length at most $d$. As in the coupling proof, the fresh estimate is conditional on the synthetic sums, before requiring successful matching.

Consequently
$$
 J_\sigma=\frac{g_\sigma qd+L-z}{\ln2}+O(d)
$$
outside probability $O_D(L^{-D})$. The iid log ratio process on grid points is increasing through $10L$ steps with the same probability guarantee by exponential concentration on each block. Thus the late event requires
$$
 W_k\le L-z-400d,\qquad
 k=\frac{L-z}{\lambda}+\frac{s\ln2}{g_\sigma}+O(d)
$$
up to that failure probability, with a fixed grid point rounded sufficiently far down to precede $qd$. For the early event the inequality reverses and one uses $-s$ and rounds sufficiently far up. By the iid exponential moment $\psi(t)=t^2+O(|t|^3)$ of the centered halving count, these tails have probability at most $\exp(-(1-o(1))\Delta^2/(4k))=\exp(-(1-o(1))I)$. Indeed the required deviation of $S_k-2k$ has magnitude $\Delta+O(d)$ and one takes a parameter of magnitude $\Delta/(2k)$. Take $D$ large compared to the constant bounding $I/\ln L$.

The two upper-bound ranges suffice by subsequences, since from any sequence one can extract one with $I/\ln L$ bounded or tending to infinity. To include even starts discard those with more than $10(I+\ln L)$ initial factors of two, at probability $o(e^{-2I})$. Dividing by $2^j$ on each remaining class gives odd starts on a scaled interval with log length $L-j\ln2$ and the same $z$. Adjust the deadline by $j$. A hit during these initial halvings already gives a hit at odd time zero. Since $j=O(I+\ln L)=o(\Delta)$, all exponents change by a relative $o(1)$ uniformly. Finally an upper bound for a single fixed ternary class loses only a constant.

## 3. Lower counts for either deadline

We use the following reusable-block estimate, also central to [rStation 424](https://rstation.ai/problems/collatz/papers/424). A proof is included below. Write $\pi_m(b)=2^{-b}\binom{b-1}{m-1}$. There is a fixed unit cell $E$ modulo a power of three and an absolute $B$ such that for each fixed $U$ and all sufficiently large $m$, for $|b-2m|\le(U+3)\sqrt m$ and every positive odd $y\in E$, there are at least
$$
 c_0\,\pi_m(b) 2^b 3^{-m}                                    \tag{6}
$$
backward Syracuse words with $m$ odd steps and $b$ halvings, whose source belongs to $E$. We can prescribe another fixed ternary residue class instead at the source. The constant $c_0>0$ may depend on that class, but is independent of $U$. The words satisfy $V\le B$, and their reverse prefix slopes $\omega$ are bounded and uniformly exponentially decreasing with prefix length, allowing an absolute prefactor.

Choose sign $+$ for late and $-$ for early. Fix a large constant $C_*$ and take $W_*=L-z\mp C_*$. Use **all** integers
$$
 k=\frac{(h_0\pm s)\ln2-W_*}{g_\sigma}\ \pm v,\qquad
 \sqrt L\le v\le2\sqrt L ,
$$
and for each take $b$ the nearest integer to $(W_*+k\ln3)/\ln2$. Then $W=b\ln2-k\ln3=W_*+O(1)$ and $b+\sigma k$ is strictly later or earlier than the corresponding deadline as required. Also $k\sim L/\lambda$ and $2k-b=\pm\Delta+O(\sqrt L)$.

Fix $U$ large and put $j=\lfloor (2k-b)^2/(U^2 k)\rfloor\sim4I/U^2$. Split $k$ into $j$ integer block lengths $m_i$ differing by at most one. They tend to infinity since $I=o(L)$. Split $b$ into integer $b_i^0$ by rounding $b m_i/k$ up or down, preserving the total. Allow
$$
 b_i=b_i^0+t_i,\quad |t_i|\le\lfloor\sqrt{m_i}\rfloor,\qquad \sum_i t_i=0.
$$
Then $|b_i-2m_i|\le(U+2)\sqrt{m_i}$ for all large $L$. The number of choices is at least a constant times
$$
 k^{-1/2}\prod_i(2\lfloor\sqrt{m_i}\rfloor+1).
$$
Indeed, for independent uniform integer shifts in the displayed ranges, the sum has variance $O(k)$ and a symmetric unimodal mass function. Unimodality follows by iterated convolution, since a symmetric unimodal mass is a mixture of centered discrete uniform laws, and two such uniforms convolve to a symmetric trapezoidal mass. The mass at zero is maximal and Chebyshev puts at least half the probability on $O(\sqrt k)$ integers.

For each $k,b$, write $R=2^b3^{-k}$ and use all odd roots $y\in E$ with $Y-X/2\le R y\le Y-X/4$. Their number is $\gg X/R$ since $X/R\asymp e^z$ and the modulus is fixed. Concatenate the blocks in reverse order, prescribing the desired initial class in the last block. Each full block has $\omega\le e^{-\lambda m_i/2}$ for large $L$, so the combined offset is bounded by $2B$. Every reverse prefix slope is at most $C'e^{-c' l}$ for length $l$, with absolute constants. Thus $x=R(y-V)$ belongs to $[Y-X,Y)$ for large $L$ since $R=o(X)$.

The terminal values satisfy $y/y_*\asymp e^{\pm C_*}$ with absolute comparison constants. For late counts, take $C_*$ large enough to ensure all earlier odd values exceed $y_*$, by the bounded offsets and slopes. All intermediate states exceed the next odd value. For early counts the terminal height is below $y_*$. These implications hold on both clocks.

At each fixed $k$ all counted starts are distinct by uniqueness of the forward orbit and the fixed splitting of $k$. Across $k$ each start occurs only boundedly often. Indeed the ratio of two possible terminal heights for the same sign is bounded by an absolute constant. For any counted word every earlier odd state at reverse distance $l$ has height at least $e^{c'l}y/(2C')$. Thus two counted $k$ for the same start must differ by a bounded amount.

Stirling's formula gives $\pi_{m_i}(b_i)\ge c_1m_i^{-1/2}\exp(-(U+3)^2/4)$ with absolute $c_1>0$ for fixed $U$ and sufficiently large $L$. Multiplying (6) over the blocks, summing over shifts, roots and the $\asymp\sqrt L$ choices of $k$, and using the multiplicity bound gives a count at least
$$
 c_2 X (c_3 e^{-(U+3)^2/4})^j
$$
with positive constants independent of $U$, using the worst $j$ in the range. First let $L$ grow with $U$ fixed, then send $U$ to infinity. This proves the lower estimates in (2). Varying $k$ was important for $I$ smaller than $\ln L$ because the fixed-total factor $k^{-1/2}$ alone could cost more than the claimed exponent.

## 4. Verification of the reusable-block input

We give details to specify the external inputs to (6). This is a version of the selected-block method of El Jaouhari, as presented with exact totals in [rStation 10, §4](https://rstation.ai/problems/collatz/papers/10). Use the transfer notation of [rate.md, §2](rate.md#2-a-transfer-estimate-at-small-exponential-tilt), always with fair weights $p_0$. Write $\mathcal T_{n,b}$ for the transfer restricted to length $n$ and division total $b$, and $R_{n,b}=\mathcal T_{n,b}1$. All norms on residues use normalized counting measure. Let $\Pi_k$ average on cosets modulo $3^k$.

### Mixing a fixed number of extra ternary digits

For fixed $a\ge0$, let $g$ be a normalized indicator of a class modulo $3^a$, so $g=3^a$ there. For $1\le k\le n$,
$$
 \sum_b\|\mathcal T_{n,b}g-\Pi_k R_{n,b}\|_1\ll_{a,D} k^{-D}
 \qquad(D>0).                                                \tag{7}
$$
Here is a proof from [the mixing lemma](resampling.md#1-joint-ternary-mixing). Extend the joint law of $(S_n,V_n)$ to ternary precision $n+a$. To compare it to precision $n$ the same near-scale proof works as follows. For a primitive character on the tail with conductor $3^u$ where $u$ exceeds the available number of tail letters by at most $a$, condition on the available pair sums and possible singleton as before. For the nonnegative white-point bound introduce independent additional letters up to $u$. The complete pairs originally used retain their sums and their white-point tests. At most $a+1$ new pairs have been introduced. Thus the original exponential majorant is at most $\exp((a+1)\varepsilon^3)$ times the full one in Tao's Proposition 7.3, with $\varepsilon$ his fixed phase threshold. This proves the required primitive estimate. The prefix atom bound is unchanged, and the Parseval factor squared gains at most $3^a$. This yields arbitrary power decay for the comparison at precision $n$. At fixed total $b$ the normalized indicator $g$ corresponds to translating this law by $3^n2^{-b}$ times the prescribed class representative in the terminal coordinate, which disappears on projection modulo $3^n$. Apply the original joint estimate from $n$ to $k$ to obtain (7).

### Growing the selected prefix

Fix a large integer $d_0$ and set
$$
 l_i=\lfloor d_i/100\rfloor,\quad d_{i+1}=d_i+l_i,\quad
 k_i=\lfloor d_i/20\rfloor,\quad q_i=l_i+k_{i+1}.
$$
For large $m$ let $j$ be maximal with $d_j+k_j\le m$, and put $n_i=m-d_i$. Use the first $d_0$ reverse letters satisfying
$$
 |S_{d_0}-2d_0|\le d_0^{2/3},\qquad V\le d_0^{10}.
$$
The probability of this choice set is greater than $3/4$ for $d_0$ large by the square-root moment and concentration. Each subsequent block of length $l_i$ is required only to have total within $l_i^{2/3}$ of $2l_i$. Write $\Gamma_i$ for these selected prefixes of length $d_i$.

Each selected prefix has slope at most $e^{-0.2d_i}$ if $d_0$ is sufficiently large. In any added block each reverse step increases the slope by at most $3/2$. Thus the real offset stays below $B=d_0^{10}+1$ throughout, including in the final unrestricted segment of length $n_j<q_j<0.07d_j$. Indeed each intermediate reversed slope after $d_i$ steps through such an extension is at most $\exp(-0.2d_i+0.07d_i\ln(3/2))$, which is exponentially small in the prefix length, and the offset adds one third of each slope. This gives the uniform prefix constants in (6).

Consider the partially selected density
$$
 F_i(y)=\sum_{w\in\Gamma_i}
 \mathcal T_w\left(\Pi_{k_i}R_{n_i,b-b(w)}\right)(y).
$$
The increment to $F_{i+1}$ is obtained by replacing the inner function, at $\tau=b-b(w)$, by
$$
 \sum_{v\ {\rm selected},\,|v|=l_i}
 \mathcal T_v\left(\Pi_{k_{i+1}} R_{n_{i+1},\tau-b(v)}\right).
$$
Without selection this replacement equals $\Pi_{q_i}R_{n_i,\tau}$ by conditioning on the first $l_i$ letters. Both terms depend only on the $q_i$ low digits. At the last comparison replace the inner function of $F_j$ directly by $\mathcal T_{n_j,\tau}g$ to prescribe the source class. Its precision $n_j+a$ is less than $0.1d_j$ for large $m$ with $a$ fixed.

Let $h_\tau$ be the inner difference in any such comparison. By (4) of the rate proof at each fixed prefix total, the outer difference in supremum norm is at most
$$
 (B+1)\sum_{\tau\in[b-3d_i,b]}\|h_\tau\|_1.                   \tag{8}
$$
This uses $b(w)\le3d_i$ and $3^{0.1d_i}e^{-0.2d_i}\le1$. The summed inner errors are $O_D(d_i^{-D})$ for every $D$. For a normal increment, the rejection part is bounded by the probability of rejection at length $l_i$, at most $O(\exp(-c l_i^{1/3}))$. The projection discrepancy is bounded by (7) with $a=0$. The last comparison uses (7) with the prescribed fixed $a$.

We need relative precision on the scale $\pi_m(b)$. For $d_i\ge m^{1/4}$ this follows immediately on summing (8) with $D=30$, because $\pi_m(b)\gg_U m^{-1/2}$. For $d_i<m^{1/4}$ the last comparison does not arise. The ordinary inner differences at precision $q_i$ are convolutions in $\tau$ of the corresponding differences formed with just $q_i$ letters and the independent tail sum of $n_i-q_i$ letters. This follows by projecting to the first $q_i$ letters, including for the rejection term which depends on the first $l_i$. Sum the absolute differences first at the shorter length. Their full sum is $O_D(d_i^{-D})$ by the same estimates.

For initial totals $t\le m^{1/3}$, and $\tau\in[b-3d_i,b]$, Stirling's formula gives
$$
 \pi_{n_i-q_i}(\tau-t)\le 2\pi_m(b)
$$
uniformly for large $m$ at fixed $U$. Indeed the length shift is $O(m^{1/4})$, the argument shift $O(m^{1/3})$, both $o(\sqrt m)$ on this central range. Larger $t$ cost $O(\exp(-c m^{1/3}))$ by exponential Markov at length $q_i\ll m^{1/4}$, even allowing both terms of the difference. Thus (8) in the shorter range is at most
$$
 (B+1)\left(O_D(d_i^{1-D})\pi_m(b)+O(e^{-c m^{1/3}})\right),
$$
with constants independent of $U$ once $m$ is large enough. Since $d_i$ grows geometrically we can fix $d_0$ sufficiently large, independently of $U$, that all comparisons together cost less than $\pi_m(b)/8$ for all sufficiently large $m$. The constants for a prescribed source class occurred only in the last comparison, which is $o_U(\pi_m(b))$ for any fixed class.

With $d_0$ fixed, $F_0/\pi_m(b)$ converges uniformly on its finite quotient to the depth $d_0+k_0$ density obtained by imposing only the initial selection. For each fixed word of that length the remaining sum probability divided by $\pi_m(b)$ tends to 1 by Stirling. The ratio is uniformly bounded by a constant depending on $U$ by the maximum of the negative binomial mass, so summation is justified. This density has mean greater than $3/4$ and vanishes away from ternary units. Take any unit cell $E$ of that depth where the density is at least $3/4$. The full selected density with final condition $g$ is then at least $\pi_m(b)/2$ everywhere on $E$ for large $m$. Each counted word contributes $3^m 2^{-b}3^a$. This proves (6), including the possibility of taking the prescribed class to be $E$ itself.

This last argument is a derivation of a known input. The substantive upper-bound question in (2) is to control all words of atypical total in a true interval where the initial independent bits alone do not reach the deadline.
