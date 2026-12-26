# A drift certificate and a matching ordinary-prefix benchmark

All logarithms in the bounds are natural. Count every $U:x\mapsto 3x+1$
and every legal $D:x\mapsto x/2$ separately. Write
$$
 d(p)=\ln 2-p\ln 3,\qquad F(p)=\frac{1+p}{d(p)}
$$
for $0\le p<\ln 2/\ln 3$. This note builds on the dyadic stages in
[the historical draft](../initial/Proof.md), Section 7.

## Results

The upper bounds need a uniform $O((\ln n)^2)$ finishing procedure,
as in Sections 1–3 of the draft. The lower bounds stand independently.
The constants in each exceptional-set estimate are positive and absolute
unless a parameter is specified.

* Put $\mu=417543/1048576$. Apart from
  $O(N\exp(-c(\ln N)^{1/3}))$ integers $n\le N$, there is a path to 1
  of length at most
  $F(\mu)\ln n+O((\ln n)^{2/3})$. Here $F(\mu)<5.469$.
* With the same order of exceptional count, there is also a path of
  length at most $(3/\ln(4/3))\ln n+O((\ln n)^{2/3})$ for which **all**
  exceptions ($U$ applied at even inputs) are confined to the last
  $O((\ln n)^{2/3})$ operations.
* For either result, if the finishing bound is $o((\ln n)^2)$ as in
  Section 4 or 6 of the draft, the error can instead be $o(\ln n)$
  with $O(N\exp(-c\sqrt{\ln N}))$ exceptional starts. In the second
  result the terminal part is then $o(\ln n)$ as well.
* Conversely, for every $\epsilon>0$ there is an $\eta>0$ such that
  except for $O_\epsilon(N^{1-c_\epsilon})$ integers $n\le N$,
  **every** path to 1 with at most $\eta\ln n$ exceptions has length at
  least $(3/\ln(4/3)-\epsilon)\ln n$. Their positions may be arbitrary.
  Thus any fixed improvement in the leading coefficient over the
  ordinary-prefix benchmark requires linearly many exceptions in the bit
  length for almost every start.
* Even with arbitrarily many exceptions, for every fixed $p$ strictly
  between 0 and the positive root of
  $(1+p)\ln(1+p)-p\ln p=\ln 2$, one has $\tau(n)\ge F(p)\ln n$
  apart from $O_p(N^{1-c_p})$ starts. The limiting coefficient here
  is about $3.4934$.

The upper bounds count two different choices of path, with no simultaneous
claim about the exceptions on the fastest path. These are density
statements. A power saving in the exceptional count refers to the lower
bounds.

## Local potential

Set $m=2^k$. Suppose there is a real function $V$ on the residues
$0,\ldots,m-1$ such that at every $x$ at least one of the following holds.
$$
\begin{aligned}
  V(x)&\ge 1+V((3x+1)\bmod m),\\
  x&\text{ is even and }\quad
  V(x)+\mu\ge \tfrac12\big(V(x/2)+V(x/2+m/2)\big).
\end{aligned}
$$
Use $U$ when the first inequality holds and $D$ otherwise. An uninterrupted
run of $U$ has length at most $B=\max V-\min V$.

For $k=1$ take $V(0)=0,V(1)=1,\mu=1/2$. This is ordinary Collatz,
and $F(1/2)=3/\ln(4/3)$. For $k=24$ the program
[lookahead.cpp](lookahead.cpp) verifies the inequalities with
$\mu=417543/1048576$. It constructs a potential in units of $2^{-20}$
by 65 iterations, minimizing the estimated up-step cost plus future
potential to the next halving. After construction it checks the two
one-operation inequalities directly. There is no need for the iteration
to converge or the policy to be optimal. During construction the entries
after $t$ iterations are between $0$ and $t2^{20}$ since the even
inputs can halve immediately and the odd inputs need only one $U$ to
reach an even one. Relaxation lowers nonnegative integers so terminates.
Sums and indices in the search fit 32 bits, and the final comparisons
use 64-bit signed arithmetic. For the numerical inequality on $F$ one
can use $\ln 2>0.693147$ and $\ln 3<1.098613$, for example by summing
$2\sum_{i=0}^{11} z^{2i+1}/(2i+1)$ at $z=1/3,1/2$ and bounding the
positive tail by $2z^{25}/(25(1-z^2))$.

Choose the input uniformly modulo $2^{k+h}$. After $i$ halvings the
policy has used at most the original low $k+i$ bits. Conditional on
those bits, a change of $2^{k+i}t$ in the input changes the current
value by $3^a 2^k t$ where $a$ is the number of upward operations so
far. All the upward operations before the next halving are fixed by
the same bits. At that halving the next residue is therefore one of
the two in the second inequality with equal conditional probabilities,
since the multiplier of $t$ is odd after removing $2^{k-1}$.

Let $A_h$ be the number of upward operations up to the $h$-th halving.
For each segment through a halving take its up count plus the change
in $V$. Its conditional mean is at most $\mu$. After centering by that
mean the two equiprobable values are $\pm w$, with $|w|\le B/2$.
The conditional exponential moment at $u>0$ is
$\cosh(uw)\le\exp(u^2B^2/8)$ by the power series. Iterating, applying
Markov's inequality and optimizing $u$ gives
$$
 \Pr(A_h>(\mu+\delta)h)\le
 \exp\!\left(-\frac{2(\delta h-B)^2}{h B^2}\right)
 \quad\text{when }\delta h>B>0.
$$
The $B$ in the subtraction accounts for the net change of potential.

## From a fresh residue to many stages

Work with $N\le n<2N$, $L=\ln N$, and either $T=L^{1/3}$ or
$T=\sqrt L$. At a current value $y$ put $s=\lfloor\log_2 y\rfloor$.
Stop the policy when $s<T$. Otherwise let
$$
 h=\lfloor s/2\rfloor,\qquad \delta_s=\gamma\sqrt{T/s},\qquad
 p_s=\mu+\delta_s,
$$
with $\gamma>0$ fixed small enough that $d(\mu+\gamma)>0$.
For sufficiently large $N$, $k+h\le s$. The whole dyadic interval
$[2^s,2^{s+1})$ consists of complete periods modulo $2^{k+h}$,
so only $O(2^s e^{-cT})$ of its starts have $A_h>p_s h$. Call them bad.

On a good start stop this stage at the first halving for which the
stage ratio $R=2^b/3^a$ satisfies $\ln R\ge h d(p_s)$. This happens
by halving $h$. In particular $a\le p_s h$, $b\le h$, so
$$
 a+b\le F(p_s)\ln R\le F(\mu)\ln R+O(\delta_s s).
$$
Each completed stage ends at a record ratio among all prefixes so far,
since only halvings can raise the ratio. If $R_*$ is the cumulative
ratio and $C$ the normalized offset, every $U$ adds the immediately
preceding ratio divided by 3 to $C$. The cost of completed stages is
$O(\ln R_*)$ by summing the first inequality. Hence
$$
 y=(n+C)/R_*=n/R_*+O(\ln R_*).
$$
The same argument within one stage gives
$y_{\rm next}=y/R+O(s)$. Since $\ln R\gg s$ we have
$s_{\rm next}\le (1-c_1)s$ for some $c_1>0$ and all sufficiently large
$s$. Summing the errors costs $O(\sqrt{LT})$.

At every active boundary $R_*\le 4N/y$, by induction. This holds
initially. The next ratio is at most $(4N/y)\sqrt y\le 4N$, so the
displayed estimate has error $O(L)$. If the new boundary is active,
its value is at least $2^T\gg L$, and the induction follows. In
particular the final ratio is at most $4N$ as well.

We must count the first bad start on the path without presuming
uniformity after previous stages. At its boundary the two cumulative
counts have $O(L^2)$ possibilities and determine $R_*$. For fixed
bad $y$ and counts there are $O((N/y)L)$ possible $n$ by the displayed
estimate. Summing over the bad values in each of $O(L)$ dyadic ranges
bounds the number of exceptional $n$ by $O(NL^4 e^{-cT})$. Reduce $c$
to absorb the polynomial. On all other starts the completed stages
cost at most $F(\mu)\ln n+O(\sqrt{LT})$. The remaining input has
logarithm $O(T)$, so costs $O(T^2)$ with the quadratic theorem,
or $o(T^2)$ with a subquadratic theorem. This proves the two upper
bounds on $[N,2N)$. To sum over dyadic ranges up to $N$, discard the
$O(\sqrt N)$ smallest starts and use $\ln x\gg\ln N$ on the others.

## Lower bounds by recording new maxima

Fix $0<p<1/2$, a small constant $0<\rho<1/2$ and again $L=\ln N$ on
$[N,2N)$. We can restrict attention to paths of at most $20L$ steps,
as longer paths already suffice for the lower bounds. Put
$$
 h=\left\lfloor\frac{\rho\log_2 N}{2}\right\rfloor,\qquad
 q=d(p)h,\qquad \beta=\frac{d(p)}{\ln 2}>0.
$$
Starting at a cumulative ratio record, end a stage at the first new
ratio at least $e^q$ times the starting record. Its gain in log ratio
is between $q$ and $q+\ln 2$. Call an integer $y$ bad if there is a
legal word from it ending with a halving, with some $\beta h\le b\le h$
halvings and at most $p b$ upward operations. For the exception-restricted
version additionally require at most $E=\lfloor 2\eta L\rfloor$
exceptions in the word.

A stage from a start that is not bad must take **more** than $h$
halvings. Indeed any earlier crossing would require $b\ge\beta h$ and
$a\ln 3\le b\ln 2-q\le pb\ln 3$. Moreover the prefix through halving
$h$ must itself use more than $p h$ upward steps. Thus each completed
stage costs at least $(1+p)h=F(p)q$ for the path class in question.

Here are two bounds for the fraction of bad residues modulo $2^h$.

1. For at most $E$ exceptions, fix the vector of their numbers $e_i$
   between successive halvings, including the initial segment. If
   $r_i$ is the parity of the input to this segment, the number of $U$
   operations in it is exactly $r_i+2e_i$ because $U$ flips parity.
   For each fixed nonnegative vector the $r_i$ are fair independent
   bits under a uniform input modulo $2^b$. Indeed the first bit is
   fair and conditional on it the first segment leaves a uniform
   residue modulo $2^{b-1}$ by the odd translation multiplier. Thus
   $\sum r_i\le pb$ has probability at most
   $\exp(-2(1/2-p)^2 b)$ by the same exponential-moment argument as
   above. There are $\binom{b+E}E$ vectors of sum at most $E$. For
   any fixed $p,\rho$, choose $\eta$ sufficiently small. Since
   $\binom{h+E}E\le(e(h+E)/E)^E$ for $E>0$, its log divided by $h$
   tends uniformly to zero as $\eta\downarrow0$ for large $N$.
   The union bound over vectors and $b$ now gives $O(e^{-cL})$.
2. For unrestricted paths, any fixed word with $b$ halvings is legal
   on at most one residue modulo $2^b$, by the endpoint equation with
   odd coefficient $3^a$. With $a\le pb$ there are at most
   $(1+b)\exp(b[(1+p)\ln(1+p)-p\ln p])$ words, by the binomial bound
   on $\binom{a+b}a$ obtained from the binomial theorem. Thus the same
   $O(e^{-cL})$ bound holds whenever the expression in brackets is
   strictly less than $\ln 2$.

At every stage start with cumulative ratio $R_*<N^{1-\rho}$, its
record property gives $0\le C\le 20L R_*/3$. Hence
$N^\rho\le y\le 2N+O(L)$ and $R_*\le 4N/y$ for large $N$.
All relevant dyadic intervals consist of complete periods modulo
$2^h$. The same counting argument as above, now allowing **all**
possible record boundaries over all paths, shows that only
$O(N L^4 e^{-cL})$ starting integers can have any such bad record.
This counts possible original integers through the short interval
$n=R_* y-O(L R_*)$, so there is no additional union over paths.

The final ratio of any path to 1 is at least $n$. Complete stages
until the cumulative ratio reaches $N^{1-\rho}$, which is possible
since the next required threshold is at most $N^{1-\rho} e^q<N$.
There are at least $(1-\rho)L/(q+\ln 2)$ stages. Outside the exceptional
set the length is therefore at least
$$
 F(p)(1-\rho)L\,\frac{q}{q+\ln 2}.
$$
For the restricted case choose $p$ sufficiently close to $1/2$ and
$\rho$ sufficiently small for the desired $\epsilon$. The bound
$E\ge\lfloor\eta\ln n\rfloor$ holds for large $N$. For the unrestricted
case first increase the requested $p$ slightly within the open range,
then take $\rho$ sufficiently small. In both cases $\ln n=L+O(1)$
and dyadic summation gives the asserted power saving.
