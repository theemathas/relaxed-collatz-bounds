# Simultaneous lower tails with variable exception budgets

The Lean proof in [VariableLower](../../Bounds/VariableLower.lean)
uses a single moving barrier and discrete smoothing to obtain the
finite version of the [earlier result](../recurrence/variable-lower.md).
Only standard Lean axioms occur in the audit. It is independent of
the uniform reachability theorem and its certificates.

Write $c=3/\log(4/3)$, using natural logarithms. There is an absolute
constant $C>0$ such that for all integers $N\ge1$ and real $E\ge1$,
at most $50000N e^{-E}$ integers $1\le x<N$ admit a trace to $1$
with $e\le E$ exceptions and
$$
 a+b < c \log x - C\sqrt{E\log x}
$$
where $a,b$ are its counts of ups and halvings. This is
`Bounds.Variable.lower`. Applying it with $E=u+e$ for each
$e\ge0$ gives `Bounds.Variable.simultaneous`. Outside at most
$100000N e^{-u}$ integers, **every** such trace satisfies
$$
 a+b\ge c\log x-C\sqrt{(u+e)\log x}
 \qquad (u\ge1\text{ fixed}).
$$
Indeed $\sum_{e\ge0}\exp(-e)\le2$. Lean sums only over
$e<\lceil\log N\rceil$, since a violation forces $u+e<\log x$.
All statements include the case of zero exceptions.

## The maximal family estimate

Use the [weighted dyadic family](aggregate.md) with cost $C_t$,
phase $w$ and constants $P,K\ge1$. For a horizon $h$, $\lambda>0$
and $t=P/\lambda$, the probability that at some level $i\le h$
the exponential weight $\exp(\lambda(i/2-C_t))$ is at least $R>0$
is at most
$$
  R^{-1}\exp(K(1+\lambda^2 h)).
$$
Here $C_t$ is evaluated at level $i$. In
[VariableMaximum](../../Bounds/VariableMaximum.lean) the weights
form a submartingale on the finite binary tree. The minimizing
prefix, after trimming any trailing ups, lifts to the two children
with terminal states differing by a power of $3$. One ordinary
shortcut at each terminal state spends a total of one up, so the
mean centered saving cannot decrease. Apply the tangent inequality
for the exponential. On paths that have already crossed $R$, count
the current weight minus $R$, and on other paths count zero.
The expected excess is nondecreasing because a new crossing contributes
nonnegative excess. This proves the displayed probability estimate.

## A test at a fixed halving count

Set $L=\log N$, $\beta=\log 2-\tfrac12\log 3\in[1/20,1]$,
$T=\sqrt{EL}$, $Q=P+2K+3$, $A=10^6 Q$, and $C=10000A$. For
the remaining log scale $s=L-\beta j>0$ at halving count $j$, use
$$
 g(s)=\sqrt{E\sqrt L\sqrt s},\qquad
 F(s)=A(2T-g(s)),\qquad m=\max(0,\lceil j/2-F(s)\rceil).
$$
Test only if $s\ge10AT$. For $x>0$ allow all $a\ge m$ with
$3^a/2^j\le1$ and all integral states $y=3^a x/2^j+Z$ with
$0\le Z\le16$. The test succeeds if some path from one such state
uses $v$ ups, $n\le h=\lfloor s/4\rfloor$ halvings and at most $E$
exceptions, with
$$
   n/2-(a-m)-v\ge Qg(s).
$$
The mass of successes in $[0,N)$ is at most
$$
   3N(s/L)\exp(-E). \tag{1}
$$

To see this, take $\lambda=g(s)/s$, $q=\sqrt{L/s}\ge1$ and
$R=\exp(\lambda Qg(s)-PE)$. The dyadic bound above is at most
$\exp(-3Eq)\le (s/L)\exp(-E)$ using
$\lambda^2s=Eq$ and $\log q\le q-1$.

For transfer to the interval, for each successful $x$ take all
integers $r$ with $3^m(x-1)\le r<3^m x$. Write
$r/2^j=i+w$ with integral $i$ and $0\le w<1$. Then the same $y$ has form
$3^{a-m}(i+w)+Z'$ with $0\le Z'\le17$. The dyadic family at phase $w$
therefore attains $R$. These sets of $3^m$ witnesses are disjoint
across $x$. Conversely split $0\le r<3^mN$ by the remainder modulo
$2^j$ to fix $w$. Completing to full periods of $2^h$ possible $i$
costs at most a factor three because $2^{j+h}\le3^m N$. Indeed
$j\log2-m\log3\le\beta j+2AT\log3$ and $h\log2\le s/4$.
This proves (1), via [VariablePulse](../../Bounds/VariablePulse.lean),
[VariableWindow](../../Bounds/VariableWindow.lean),
[VariableScale](../../Bounds/VariableScale.lean) and
[VariableTail](../../Bounds/VariableTail.lean).

## A late first crossing forces many tests

A violating path forces $E<\log x$. The part with $\log x<L/2$
costs at most $2N\exp(-E)$ by $x\le N\exp(-E)$. Otherwise
$T\le 2\sqrt{E\log x}$. At any prefix let $d=b/2-a$. Its linear
log gain is $\beta b+d\log3$, and the gain at the end is at least
$\log x$ by the nonnegative affine error. Hence the terminal $d$
satisfies $d>2AT$, using $c\beta=3/2$, $c\le30$ and
$$
 c\log x\le a+b+(1+c\log3)d.
$$
Choose the smallest halving count $b$ admitting **any** prefix
with at most $E$ exceptions, $a+b+1000AT<cL$ and
$d\ge F(L-\beta b)$. Extend $g$ by zero for negative arguments.
Such a $b$ exists by the terminal bound. At every earlier cut the
saving is below the corresponding barrier. In particular
$d\le2AT+1/2$ by cutting one halving earlier. Combining with the
length cutoff yields $s=L-\beta b\ge10AT\ge1000$.
See [VariableFirst](../../Bounds/VariableFirst.lean).

If $b\le L/4$, the test at $j=0$ already succeeds. Otherwise put
$M=\lfloor s/100\rfloor$ and consider the integer score
$9b-16a=b+16d$. For each of $M$ levels
$$
 9b-16a-18M+9k,\qquad 0\le k<M,
$$
take its first crossing on the chosen prefix. These levels are
positive since $b>L/4$ and $d>0$. Crossings occur on halvings and
overshoot by at most eight, so their halving counts $j$ are distinct.
Every suffix to a crossing has counts $u,v$ with $16u\le9v$, hence
$3^u/2^v\le(15/16)^u$. The affine error there is at most
$\sum_{u\ge0}(15/16)^u=16$, summing the effect of ups with $u$
later ups. [VariableCut](../../Bounds/VariableCut.lean) constructs
all the cuts simultaneously by induction on a trace.

For the remaining segment to the barrier, with $v$ ups and
$n=b-j$ halvings, we have $9M<9n-16v\le18M$. The barrier increases
toward later times, so the saving at $j$ is smaller than at $b$,
giving $2v\le n$. Hence $M<n\le18M$. Write $r=L-\beta j$.
It follows that $r\le2s$, $10000s\le9999r$ and $n\le r/4$.
The up count at $j$ is at least the seed $m$ for scale $r$ by
minimality of $b$. Thus even after charging its excess over $m$,
the segment saves at least
$$
 F(s)-F(r)=A(g(r)-g(s))\ge Qg(r).
$$
This proves all $M$ tests succeed. See
[VariableMiddle](../../Bounds/VariableMiddle.lean).

Finally, weight each success at $j$ by $1/(L-\beta j)$, taking only
positive remaining scales. On a late crossing the total is at least
$M/(2s)\ge1/400$. Its expected value is at most $120\exp(-E)$ by
(1) and $j<20L$. The double count in
[VariableCount](../../Bounds/VariableCount.lean) therefore gives
at most $48000N\exp(-E)$ late crossings. The early and small parts
fit within the remaining allowance.
