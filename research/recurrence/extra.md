# Fourier decay with extra trits

Use the word notation and paired-bit recursion in the
[base Fourier proof](tao-lean.md). Write $W_{b,r}$ for the words with
$b$ halvings and $r$ ups, $v(w)$ for the integer offset numerator, and
$u_m(w)=2^{-b}v(w)\bmod 3^m$ in $[0,3^m)$.

## What changes

For every fixed natural $A$ there are constants $B,C>0$ such that,
for $e\ge1$, $Be\le r$, every $b$, every $0\le g\le1$ on
the nonnegative integers, and every nonnegative integer $k$,

$$
 2^{-b}\sum_{w\in W_{b,r}}3^{-e}\sum_{0\le j<3^e}
       g(u_r(w)+3^rj)
 \le
 2^{-b}\sum_{w\in W_{b,r}}
       g\big((u_{r+e}(w)+3^rk)\bmod 3^{r+e}\big)
       + C r^{-A}.
$$

The word still has just $r$ ups. The modulus now has $r+e$ trits.
The constant $B$ can depend on the requested exponent $A$. Keeping
$b$ fixed and the normalization $2^{-b}$ matters, as the estimate is
for joint mass and does not divide by the marginal probability of $b$.

Apply [Bounds.Tao.extra_projected](../../Bounds/ExtraTranslate.lean)
to [Bounds.Tao.decay](../../Bounds/ExtraIter.lean). There is also a
complex version `extra_translate` bounding the absolute change against
any periodic test of $v(w)$ of norm at most one, under translation by
any multiple of $3^r$. The Lean proofs use only `propext`,
`Classical.choice` and `Quot.sound`. The argument here is a guide to
the proof, without a claim of priority.

## Paid precision

At precision $s$ a [loose envelope](../../Bounds/ExtraFrame.lean)
$0\le F(s,k)\le1$ has period $3^s$ in $k$, equals one up through
$s=e+1$, and satisfies the usual paired-bit bound at $s\ge e+2$.
To get an inverse power at $s$ only a constant multiple of $e$, first
quantify how many steps we need to save a factor $q$.

For [Pulses.power](../../Bounds/PulsePower.lean), take
$m$ constant with $\rho^m\le1/2$, where $\rho=(3+9999/10000)/4$.
Use $k=m(\lfloor\log_2 q\rfloor+2)$, $T=k+2$, $K=4^T$.
The binomial variance bound from the base proof, with $n=2d$, gives
a one-step shift error at most $1/(qK^2)$ for $d\ge4q^2K^4$.
All shifts needed through $T$ pairs are at most $K$. Iterating the
pair estimate now bounds the binomially averaged majorant by
$$
                  \rho^k+\frac{k}{2qK}\le1/q.
$$
Thus for an absolute integer $H>0$ and all sufficiently large $q$,
$d\ge q^H$ suffices and gives $100T+1\le d$ as well.

Suppose all primitive frequencies at every precision at least
$s\ge\max(e,q^{H+1})$ already satisfy
$F\le(2/q)^n$ for some fixed $n$. At precision $t\ge40s$ center the
primitive frequency and write it as $4^d u$, $4\nmid u$.

* For $d\ge q^H$, discard the first $d$ discounts and mix over the
  binomial count $I$ of ones in $2d$ bits. When $6I\le7d$, the
  next $T$ pairs still leave precision at least $s$ because
  $5d\le4t$. The preceding pulse estimate gives a contribution
  bounded by $(2/q)^n/q$. The exceptional binomial tail contributes
  at most as much, since it absorbs $(3d)^{n+1}$ for large $d$.
  See [long_cost](../../Bounds/ExtraLong.lean).
* For $d<q^H$ one fixed discount costs at most $2q^H$ precision.
  The [band induction](../../Bounds/ExtraBand.lean) takes the larger
  of the long-case bound and the previous bound times the discount.
  After $q$ such steps the discount power is at most $1/q$.
  Total precision $50s$ suffices for the improved bound $(2/q)^{n+1}$.

Starting with $n=0$, iterate up to $n=(H+1)A$. At final precision
$t\ge50^n e$, choose the largest $q$ with $50^n q^{H+1}\le t$.
This gives $F(t,k)\ll_A(1+t)^{-A}$ for primitive frequencies, enlarging
the constant on the bounded initial range. This is the
[decay theorem](../../Bounds/ExtraIter.lean).

## From coefficients to tests

The [paired Fourier coefficients](../../Bounds/EntropyExtraPair.lean)
retain $e$ extra trits throughout the recursion. At precision $s$
the occupied count is $s-e$. Summing absolute values over any initial
range of halving counts and padding the first $e+2$ precisions to one
gives a loose envelope. The [lifted envelope](../../Bounds/EntropyExtra.lean)
absorbs $3^t$ in a frequency by reindexing the precision. In particular,
for $3^{h+1}\nmid k$, $B_0 e\le r'$ and any $b$,
$$
  \left|\sum_{w\in W_{b,r'+h}}
  \exp\big(2\pi i k v(w)/3^{e+r'+h}\big)\right|
  \ll_A 2^b(1+r')^{-A}.
$$
The phase here uses $v$ directly since multiplication by $2^b$ in the
frequency preserves its ternary valuation.

For [the slicing argument](../../Bounds/ExtraSlice.lean) take
$R=e+r$, $\ell=\lfloor8R/5\rfloor+1$ and apply the base prefix
energy estimate at modulus $3^R$. For the change of a test under a
translation by $3^r k$, only frequencies not divisible by $3^e$
contribute. For a prefix with $j$ ones and $8j<7R$ the suffix has
$r-j$ ones. Use $h=e-1$, $r'=r-j-h$ in the coefficient estimate at
exponent $2A+3$. If $40(B_0+1)e\le r$, then $B_0e\le r'$ and
$r'+1\ge R/40$. All remaining slice estimates, including the
exponential tail for large $j$, apply at the larger precision $R$.
Summing the slices and absorbing the polynomial costs gives
`extra_translate`.

Finally apply that theorem to the test of $2^{-b}v$ with translations
$2^b3^r j$ and $2^b3^r k$ separately. Average over $j$, using
$u_{r+e}\equiv u_r\bmod 3^r$. This proves the displayed projection
with at most a factor of two in the constant.
