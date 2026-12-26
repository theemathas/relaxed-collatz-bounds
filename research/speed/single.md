# A square-root saving with one optional exception

Run `lake --no-cache build Bounds.LadderSingle` from the project root.
Namespace `Bounds.Single` uses Lean 4.28.0. The policy uses upfront
knowledge of the input's low bits. No online-control assertion is made.

## Formal statements

* `finite` gives a policy on the low $n$ binary digits with
  exactly $n$ halvings, at most one exception on every input, and
  average up count at most $n/2-m/2$ whenever
  $m\ge 1$ and $n\ge 320m+10m^2$. All input residues have equal weight.
* `single` specializes this to $n=340m^2$, as in
  [the first-session argument](../recurrence/one-exception.md).
  `single_mean` shows that the average minimum weighted up cost
  (price $t\ge 0$ per exception) is at most $n/2-m/2+t$.
  Since the number of halvings is fixed, this gives average total
  length including the premium at most $3n/2-m/2+t$.
* `gap_rate` shows
  $$\frac1{1360+160t}\le \frac12-\mu(t),\qquad t\ge0,$$
  by using $m=\lceil 1+4t\rceil$ and $n=320m+10m^2$.

## A finite version of the comparison

Follow an ordinary primary candidate and, when available, a second
candidate which has already used an exception. Compare after every
halving. One ordinary step means one halving, preceded by one up if
the input is odd. Let $k$ be the primary's lead in up count. At zero
discard the second candidate. Over five more ordinary steps try a
launch on $28\bmod32$. The primary then uses three ups, while two
successive ups followed by five halvings give a lead of one at the
cost of one exception. On the other classes the primary continues alone.
The launch cost parameter is $5\cdot32=160$.

On an active comparison, the states on still unexposed bits $i$
have the joint form $X=x+3^ksi$, $Y=y+si$ with $s$ odd. When $x,y$
have opposite parity, the two possible next bits give opposite changes
of the lead. When they agree, write $\nu=\nu(k)=v_2(3^k-1)$ and set
$$
 W(k,x,y)=
 \sum_{i=0}^{\nu-1}[x\equiv y\bmod 2^i]+2[x\equiv y\bmod 2^\nu].
$$
For $k>0$ this lies between $1$ and $\nu+2$. The waiting charge is one
on a mismatch. Otherwise its mean at the next step is exactly $W-1$.
The top indicator uses the fact that, conditional on agreement through
$\nu$ bits, exactly one child agrees through the next bit, since
$(3^k-1)s$ has valuation $\nu$.

Define $V_m(m)=0$ and
$$
 V_m(k)-V_m(k+1)=160+2\sum_{j=1}^k(\nu(j)+2),\qquad 0\le k<m.
$$
The bound $\nu(j)\le 2+v_2(j)$ and Legendre's factorial estimate
give $V_m(0)\le 160m+5m^2$. Use $F=V_m(k)$ at $k=0,m$ and otherwise
$$ F=V_m(k)-(\nu(k)+2)+W(k,x,y). $$
The exact waiting identity and the two-point update show that
$F$ dominates one plus its next-step mean in the interior. At zero,
the five-step launch uses at most $5+(31V_m(0)+V_m(1))/32=V_m(0)$.

With $u_n(x)$ the ordinary up count and $a_n(x)$ the best up count
under a one-exception cap, average
$\min(a_n(X), u_n(Y)-k)$ over $n$ unexposed bits. For every $q\ge0$
with $qn\le m$ the comparison theorem bounds this by
$$ n/2+q(F-n). $$
The proof is induction on $n$. At $k=m$ the ordinary secondary alone
suffices. Else use the potential inequalities and the ordinary primary
cost, which averages $1/2$ per halving. At zero there may be fewer
than five bits left, in which case $F\ge160$ suffices. Starting at
$X=Y=i$, $k=0$ and setting $q=m/n$ proves the saving when
$n\ge 2V_m(0)$. The policy is extracted separately by choosing stable
minimizing traces, so no path pays for discarded exceptions.

## Modules and trust

In order, the modules prefixed by `Bounds.LadderSingle` are
`Val`, `Step`, `Wait`, `Potential`, `Choice`, `Pair`, `Launch`, `Induct`
and the unsuffixed public theorems. No new axiom, admission or native
evaluation is used. The printed axiom lists for the final declarations
contain only `propext`, `Classical.choice`, `Quot.sound`.

## Consequences for prices and hard budgets

Build `Bounds.LadderSingleCurve` for these consequences, including
the intermediate `Bounds.LadderSingleSpeed`. Write
$B=3/\log(4/3)$, $S(r)$ for the typical shortest length with
premium $r$ per exception, and $F(\rho)$ for the typical shortest
length with at most $\rho\log x$ exceptions. Both typical lengths
are coefficients of $\log x$.

For $r\ge0$ define $L=1+S(r)\log 3$. The boundary equation gives
$$
 (B-S(r))\left(\log 2-\tfrac12\log3\right)
  =\left(\tfrac12-\mu(r/L)\right)L.
$$
If the saving is less than $1/16$, then $L\ge12.25$.
Using the finite policy above gives the unconditional estimates
$$
 B-S(r)\ge \frac{6.25}{100+r},
 \qquad B-F(\rho)\ge 5\sqrt\rho-100\rho
 \quad(r,\rho\ge0).
$$
The second follows by applying AM–GM to
$6.25/(100+r)+(100+r)\rho$ and taking the infimum over prices.
In particular `hard_upper` gives a saving of $4\sqrt\rho$ for
$0<\rho<10^{-4}$ outside a relative exceptional set bounded by
$\exp(-c_\rho\sqrt{\log N})$. This uses the hard-budget transfer,
which depends on the Lean compiler trust used by numerical certificates.

`orders` takes the explicit hypothesis
$1/2-\mu(t)\le C/t$ for $t\ge1$. Under this hypothesis both orders
are sharp, by the displayed identity and by choosing a price of order
$1/\sqrt\rho$. The printed axiom lists for the estimate transfer and
for the unconditional analytic estimates contain only the standard three.
