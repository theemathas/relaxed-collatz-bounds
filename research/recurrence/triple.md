# A deterministic grid for simultaneous ordinary continuations

Work in the notation of [the coalescence estimates](merge.md). Take a
positive integer $T$, a fixed constant $D\ge1$, and
$T^{-1/8}\le\eta\le 1/16$. Write $k=\lfloor\sqrt T\rfloor$.
The starting family consists of any states
$$
    3^a(x+\omega)+Z,\qquad a_0\le a\le a_0+k,\qquad |Z|\le D,
    \qquad 3^a\omega+Z\in\mathbb Z,                           \tag{1}
$$
where $a_0,a$ are nonnegative integers, $\omega$ is fixed, and $x$
has fair independent bits, exposed from the low end. Only $T$ bits
are needed. Evolve every state by ordinary shortcuts, sharing the
same bits. At each step add the parity bit to its exponent. At a
fixed time a state consists of this *cumulative* exponent and the
integer constant term in its affine dependence on the still
unexposed integer. Coalescence means equality of both, so persists.
A tie of exponents alone need not persist.

**Grid theorem.** Take any deterministic grid of exponents covering
$[a_0,a_0+k]$, including both endpoints, with consecutive spacing at
most $\lceil\eta\sqrt T\rceil$. At each grid exponent prescribe just
one representative as in (1), for instance by rounding
$3^a\omega$ down. Except with probability
$$
                        O_D(\eta\ln(1/\eta)),                 \tag{2}
$$
**every** trajectory (1) has coalesced by time $T$ with some
trajectory from the grid. In particular $O(1/\eta)$ comparison
trajectories suffice, and the assertion holds for an initial state
chosen even after seeing the bits.

One can instead pad the grid left and right to $a_0-k,a_0+2k$
when $a_0\ge k$. Below we give the short proof with this padding and
then remove the need for padding. In either formulation the grid can
have at most one representative for each exponent, and adding other
representatives or exponents cannot hurt. There is no claim about
the distribution of the grid representative reached.

## Three trajectories

Suppose the three present exponents are strictly ordered with
adjacent gaps $u,v\ge1$. Write $\sigma$ for the first subsequent
tie anywhere among the three. We claim
$$
                       \Pr(\sigma>t)\ll uv/t                   \tag{3}
$$
for all positive integers $t$, with no restriction on the current
offsets.

Until a tie the order cannot change, since an exponent increases
by zero or one. The changes to the two gaps are $p_2-p_1$ and
$p_3-p_2$ where $p_i\in\{0,1\}$ are conditionally fair. Both
differences have conditional mean zero and their product is always
nonpositive. Thus the product of the two gaps stopped at $\sigma$
is a nonnegative supermartingale. Write $P(t)=\Pr(\sigma>t)$ and
$t'= \lfloor t/2\rfloor$. At $t\ge2$, on survival through $t'$,
the conditional probability of survival to $t$ is at most
$C\min(u',v')/\sqrt t$, with $u',v'$ the gaps at $t'$. This is
the *first-tie* estimate in the proof of
[the pair bound](merge.md#survival-of-a-pair-with-different-initial-counts)
applied to either neighboring pair. Consequently
$$
 P(t)\le C\sqrt{P(t')\,\mathbb E[1_{\{\sigma>t'\}}u'v']/t}
       \le C\sqrt{P(t')uv/t}.
$$
Induction gives (3) with constant at least $\max(1,3C^2)$.

## Exposure at a short preliminary time

Let $t_0=\lceil\eta^2 T\rceil$. Discard duplicate starts from (1),
and write $N$ for their number of distinct states at $t_0$. Then
$$
                              \mathbb E N\ll_D 1/\eta.         \tag{4}
$$
Indeed sort by initial exponent, breaking ties arbitrarily.
There are $O_D(\sqrt T)$ starts because only $O_D(1)$ offsets are
possible per exponent. Count one plus the adjacent pairs not
coalesced at $t_0$ and apply
[the pair bound (1)](merge.md#survival-of-a-pair-with-different-initial-counts).
The initial gaps sum to at most $k$. More generally the expected
number of distinct states from a subinterval of exponents of length
$b$ is at most $1+C_D(b+1)/\sqrt{t_0}$.

At time $t_0$, except with probability $O_D(\eta^2)$, all the
exponents including the grid ones have moved from their initial
values by $t_0/2$ up to absolute error
$$
             H=C_D'\sqrt{t_0\ln(1/\eta)}.                     \tag{5}
$$
Partition the entire range into $O(1/\eta)$ families of width
$\le\sqrt{t_0}$ and use
[the family bound (3)](merge.md#ordinary-trajectories-from-a-family-of-starts)
with a sufficiently large $C_D'\ge2$.
We may suppose $H<k/4$ for the padded proof, since (2) holds
trivially by enlarging the constant for $\eta$ bounded away from zero.

At each time use the same common $\omega$ for all trajectories,
updating it to $(\omega+w)/2$ on exposing bit $w$. The offset
updates to $(3^p Z+p)/2$, with $p$ the current parity. Hence for
each trajectory the square root of the absolute offset has bounded
expectation, uniformly in time, since its conditional mean is at most
$$
           \frac{1+\sqrt3}{2\sqrt2}\sqrt{|Z|}+1 .
$$
It follows that except with probability $O_D(T^{-3})$ all offsets
at every time through $T$ have magnitude at most $T^{10}$, by a
union bound over $O_D(T^{3/2})$ choices. This event will **not** be
conditioned upon when testing a merger.

## Gridding with padding

Use the grid padded on both sides. On (5) every exponent from (1) at
$t_0$ lies between the current exponents of the two outermost grid
members. Along the list of grid members in *initial* order, the
absolute gaps of consecutive current exponents are at most
$2H+\lceil\eta\sqrt T\rceil\le4H$. Thus for each of the $N$ states
one can choose two current grid members bracketing it in exponent
within $4H$. No assumption of order preservation is needed. Make
these choices from information at $t_0$ only.

Conditional on that information, the probability of no tie between
the chosen state and either bracketing member by $\lfloor T/2\rfloor$
is $O(H^2/T)$ by (3). Indeed, if there is no initial tie, either
neighbor can first meet the other neighbor only by also meeting
the middle trajectory. At the first tie with a grid trajectory,
provided both offsets there have magnitude $\le T^{10}$, the
conditional probability of failure to coalesce by $T$ is
$O(T^{-3/8})$ by the pair bound with $s=1/80$. These tests use
the unused fair bits at $t_0$ and at the tie time respectively.
In particular the offset restriction for the second test uses only
information at that tie time.

Summing the two estimates over the states at $t_0$ and including
the preliminary failures gives
$$
 O_D\big(\eta^2+T^{-3}
        +(\eta^2\ln(1/\eta)+T^{-3/8})\mathbb E N\big)
 = O_D(\eta\ln(1/\eta))
$$
by (4) and the assumed lower bound on $\eta$.

## Gridding without padding

The same argument applies for all current exponents between the
current grid extremes. If the bracket fails on the left, the current
exponent differs from that of the member initially at $a_0$ by at
most $2H$, by (5), and its initial exponent was within $2H$ of
$a_0$. Similarly on the right. By (4) and its subinterval estimate
the expected number of candidate states from these two edge
intervals at $t_0$ is $O_D(\sqrt{\ln(1/\eta)})$. For each one
failing the bracket and satisfying the offset bound at $t_0$,
the pair bound against the corresponding endpoint gives conditional
failure probability
$$
                  O(H/\sqrt T+T^{-3/8}).
$$
The product with the expected number of edge states is still
$O_D(\eta\ln(1/\eta))$, proving (2).
