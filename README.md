# How fast can you solve relaxed Collatz?

The usual Collatz conjecture asks whether every positive integer eventually
reaches 1 by repeatedly applying these rules:

- If the number is even, divide it by 2.
- If the number is odd, multiply it by 3 and add 1.

The **relaxed Collatz conjecture** makes one small change. You're allowed
to multiply by 3 and add 1 even when the number is even.

This gives you a choice of what to do at every even number.

For example, starting from 28, the ordinary Collatz trajectory takes
18 steps to reach 1:

```
28 → 14 → 7 → 22 → 11 → 34 → 17 → 52 → 26 → 13
   → 40 → 20 → 10 → 5 → 16 → 8 → 4 → 2 → 1
```

But if we take advantage of the relaxed rules on the very first step,
we can get there in just 10 steps:

```
28 → 85 → 256 → 128 → 64 → 32 → 16 → 8 → 4 → 2 → 1
```

We'll call each use of the extra freedom an **exception**. Both dividing
by 2 and multiplying by 3 and adding 1 count as one step each.

The [relaxed Collatz conjecture](https://github.com/Leeham06972452/relaxed-collatz-conjecture)
has been proved. There is always some sequence of choices that reaches 1.

This repository investigates several follow-up questions:

- How many steps do you need in the worst case?
- How many steps do you need for a typical starting number?
- How much faster can you get to 1 by allowing exceptions?
- What happens if you're only allowed a small number of exceptions?

The main results have been formalized in Lean.

**The ordinary Collatz conjecture remains open.** We also haven't
settled whether every positive integer can reach 1 in $O(\log n)$
relaxed Collatz steps.

## Results at a glance

Let $\tau(n)$ be the minimum number of relaxed Collatz steps needed
to get from $n$ to 1.

| Question | Result |
| --- | --- |
| Can every starting number reach 1 relatively quickly? | Yes, in $O(\log^2 n/\log\log n)$ steps. |
| Can almost every starting number reach 1 in $O(\log n)$ steps? | Yes. |
| How long is the shortest path for a typical starting number? | Approximately $s\ln n$ steps, for a universal constant $4.425<s<5.488$. |
| Are some starting numbers substantially harder than typical ones? | Yes. Infinitely many require more than $6.7779\ln n$ steps. |
| How much time can you save by allowing a small number $k$ of exceptions? | Typically on the order of $\sqrt{k\ln n}$ steps, when $k$ grows with $n$. |
| Can every starting number reach 1 in $O(\log n)$ steps? | Open. |

Here, "almost every" means that the proportion of starting numbers
up to $N$ satisfying the claim approaches 100% as $N$ tends to infinity.
This is also called natural density one.

All logarithms written as $\ln$ are natural logarithms.

## How fast is relaxed Collatz in the worst case?

We prove that every positive integer $n\ge 3$ can reach 1 in

```math
O\left(\frac{(\log n)^2}{\log\log n}\right)
```

steps.

Equivalently, if the starting number has $L$ binary digits, the
number of steps needed is at most on the order of $L^2/\log L$.

We'd like to improve this to $O(L)$, which would be optimal up to a
constant factor. This is because dividing by 2 is the only operation
that makes the number smaller, so getting from $n$ to 1 requires at
least $\log_2 n$ steps.

The result also works for destinations other than 1. Given any
positive integers $n$ and $w$, where $w$ isn't divisible by 3, we
can get from $n$ to $w$ within the same asymptotic bound, using the
bit length of the larger number.

We also obtain a similar result when replacing $3x+1$ with $3x+c$
for any fixed integer $c$, provided the destination is reachable
and all intermediate values must be positive. The implicit constant
can depend on $c$.

[Proof overview](research/recurrence/lean-ladder.md) ·
[Lean theorem](Bounds/LogBound.lean)

## How fast is relaxed Collatz typically?

The usual probabilistic heuristic for ordinary Collatz predicts that
a typical starting number takes approximately

```math
\frac{3}{\ln(4/3)}\ln n \approx 10.428\ln n
```

steps to reach 1.

What if we allow exceptions and always make the best possible choices?

We prove that there is a universal constant $s$ satisfying

```math
4.425 < s < 5.488
```

such that, for almost all starting numbers,

```math
\tau(n)=(s+o(1))\ln n.
```

In other words, the optimal relaxed Collatz trajectory typically takes
roughly half as many steps as the ordinary Collatz heuristic predicts.

The exact value of $s$ is unknown.

This result concerns the shortest possible path, even if finding that
path requires looking arbitrarily far ahead. We prove both an upper
bound on what can be achieved and a lower bound on what any strategy
can achieve.

We also prove quantitative bounds on how frequently the shortest
path length deviates from this prediction.

[Proof overview](research/speed/lean.md) ·
[Error bounds](research/speed/tau-rate.md) ·
[Numerical bounds](research/speed/canonical-lean.md) ·
[Lean theorem](Bounds/SpeedLimit.lean)

### Some numbers are harder than others

Although the typical shortest path takes fewer than $5.488\ln n$
steps asymptotically, we prove that infinitely many starting numbers
require more than $6.7779\ln n$ steps.

So even with optimal choices, there is a substantial gap between
typical and worst-case behavior.

We don't know whether the ratio $\tau(n)/\ln n$ is bounded for $n>1$.

[Proof overview](research/speed/progression-lean.md) ·
[Lean theorem](Bounds/ProgressionLimit.lean)

## How valuable is an exception?

Suppose you're only allowed to apply $3x+1$ to an even number at
most $k$ times.

Let $\tau_k(n)$ be the shortest path length under this restriction,
or infinity if no such path exists.

This interpolates between two problems:

- With zero exceptions, you're doing ordinary Collatz.
- With unlimited exceptions, you're doing relaxed Collatz.

We prove that, for almost all starting numbers, if $k$ tends to
infinity with $n$ and $k\le\ln n$, then

```math
\tau_k(n)
=
\frac{3}{\ln(4/3)}\ln n
-
\Theta\left(\sqrt{k\ln n}\right).
```

The first term is the ordinary Collatz heuristic. The second term
describes how much faster we can go by allowing exceptions.

For example:

| Exception budget | Typical savings relative to the ordinary heuristic |
| --- | --- |
| $\ln\ln n$ | $\Theta(\sqrt{\ln n\ln\ln n})$ |
| $\sqrt{\ln n}$ | $\Theta((\ln n)^{3/4})$ |
| $\ln n$ | $\Theta(\ln n)$ |

The square-root relationship means that multiplying a small exception
budget by a factor of four doubles the predicted scale of the savings.

We prove matching upper and lower bounds up to constant factors.
In particular, even an optimal strategy cannot save substantially
more than this.

The result works even if the exception budget grows arbitrarily
slowly. For example, $k=\lfloor\ln\ln\ln\ln n\rfloor$ is enough.

**It does not apply to a fixed exception budget**, such as one
exception or zero exceptions.

[Proof overview](research/recurrence/variable-lean.md) ·
[Lean theorem](Bounds/LadderCap.lean)

### The full tradeoff curve

We also study what happens when the number of allowed exceptions
is proportional to the number of digits in the starting number.

For every fixed $\rho>0$, there is a constant $F(\rho)$ such that,
for almost all starting numbers,

```math
\tau_{\lfloor\rho\ln n\rfloor}(n)
=
(F(\rho)+o(1))\ln n.
```

This gives a limiting tradeoff curve between the number of
exceptions allowed and the shortest achievable trajectory length.

As $\rho$ approaches zero, $F(\rho)$ approaches the ordinary
Collatz heuristic constant $3/\ln(4/3)$, with a difference of
order $\sqrt{\rho}$.

This still leaves open what happens when we disallow exceptions
entirely.

[Proof overview](research/speed/price-lean.md) ·
[Lean theorem](Bounds/BudgetLimit.lean)

## What about ordinary Collatz?

Some of the techniques used in this project also give results about
ordinary Collatz trajectories, without allowing any exceptions.

Among other things, the Lean development proves that:

- For any function $f(n)$ tending to infinity, almost every starting
  number eventually reaches a value at most $f(n)$.
- The proportion of positive integers up to $N$ that eventually
  reach 1 has a limit as $N$ tends to infinity.
- The time taken to reach sufficiently small values follows an
  asymptotically Gaussian distribution under suitable conditions,
  after appropriate centering and rescaling.

We also obtain quantitative versions of these statements.

Several of these results have precedents in the existing literature.
See the [related work](research/literature.md) and
[comparison with earlier results](research/audit/limits.md).
We make no claim to priority for these results.

In particular, proving that the density of starting numbers that
reach 1 exists doesn't tell us that this density is 100%. And even
proving that it is 100% would still leave open the possibility of
an exceptional starting number that never reaches 1.

[First-passage results](research/audit/ordinary-lean.md) ·
[Density results](research/speed/basin-lean.md) ·
[Gaussian limits](research/recurrence/clock-lean.md)

## Open questions

Some of the questions we'd particularly like to answer:

1. **Can every positive integer reach 1 in $O(\log n)$ relaxed
   Collatz steps?**

2. Can we improve the worst-case bound to $O((\log n)^{2-\delta})$
   for any fixed $\delta>0$?

3. What is the exact value of the optimal typical speed constant $s$?

4. What is the leading constant in the square-root savings law for
   small exception budgets?

5. Can every positive integer reach 1 with at most one exception?
   What about any fixed number of exceptions?

## Formal verification

The proofs are written in Lean 4.28.0 using Mathlib.

The development builds on the
[original relaxed Collatz proof](https://github.com/Leeham06972452/relaxed-collatz-conjecture/tree/c647b37ea852839c70535d32f80eba1755bf1cbe).

Some theorems rely on finite computations checked using Lean's
native evaluation facilities. This means their trusted computing
base includes additional components beyond the Lean kernel.

See [LEAN.md](LEAN.md) for build instructions, dependencies,
axiom audits, kernel replay and details of the trust assumptions.

## Navigating the repository

- [Research overview](research/SESSION2.md) — detailed mathematical
  statements, proof ideas, links to Lean declarations and open questions.
- [Lean development](Bounds/) — formal definitions and proofs.
- [Theorem audit](Audit.lean) — a collection of important theorem
  statements and their axiom dependencies.
- [Related work](research/literature.md) — comparison with existing
  research.
- [Earlier research notes](research/HANDOFF.md) — additional arguments,
  attempted approaches and unresolved obstacles.
- [Initial draft](research/initial/Proof.md) — the starting point of
  this project, superseded in several respects by later results.

The research notes include exploratory arguments and conjectures.
The formalized theorem statements are the authoritative source for
what has been proved.

## AI involvement

This project was developed using AI agents, including both the
mathematical research and the Lean formalizations.

Formal verification helps establish that the stated theorems follow
from their definitions and assumptions. It doesn't by itself establish
that the definitions capture the intended mathematical questions,
that the results are novel, or that the informal explanations are
correct.

This paragraph is the only text in this repository that's written by
the human behind this account. He doesn't know what the heck he's doing.
Astra 6.3 did all the work.

## License

MIT. See [LICENSE](LICENSE).
