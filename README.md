# Quantitative relaxed Collatz

On the positive integers each $U(x)=3x+1$ costs one operation, as
does each $D(x)=x/2$ when $x$ is even. An **exception** is a $U$ at
an even input. Write $d(n,w)$ for the shortest path length and
$\tau(n)=d(n,1)$.

**Open here.** Is $\tau(n)=O(\log n)$ for all $n\ge2$?
We have neither a proof nor a counterexample. Let
$L=\log_2\max(n,w)$, with $3\nmid w$.

## Lean results

| Topic | Statement | Proof guide |
|---|---|---|
| Worst case | $d(n,w)=O(L^2/\ln L)$ as $L\to\infty$. Also for each fixed signed constant in $3x+c$ on reachable positive pairs | [Interpolation](research/recurrence/lean-ladder.md), [build and trust](LEAN.md) |
| Typical time | $\tau(n)=s\ln n+O((\ln n)^{1-\delta})$ in natural density, $4.425<s<5.488$, with $\delta>0$ | [Speed](research/speed/lean.md), [rate](research/speed/tau-rate.md), [numerical bound](research/speed/canonical-lean.md) |
| Exception budgets | A limiting curve for positive logarithmic caps and matching square-root savings for divergent sublogarithmic caps | [Prices](research/speed/price-lean.md), [changing budgets](research/recurrence/variable-lean.md) |
| Extreme inputs | $\tau(n)>6.7779\ln n$ infinitely often. Growth profiles at prescribed halving counts classified up to bounded error | [Slow lifts](research/speed/progression-lean.md), [profiles](research/speed/profiles.md) |
| Ordinary motion | Quantitative natural-density first passage, invariant sets and Gaussian limits. The density of the basin of 1 exists, with unknown value | [Visits](research/audit/ordinary-lean.md), [basins](research/speed/basin-lean.md), [clocks](research/recurrence/clock-lean.md) |

See the [Lean research handoff](research/SESSION2.md) for precise
quantifiers, links to declarations, and open questions. Most constants
are large or unspecified. All counts charge both operations.

The proofs use the [external relaxed Collatz project at revision c647b37](https://github.com/Leeham06972452/relaxed-collatz-conjecture/tree/c647b37ea852839c70535d32f80eba1755bf1cbe).
The Lean development uses native evaluation for finite checks.
Manuscripts are research drafts. See [the handoff](research/HANDOFF.md)
for dependencies, conditional routes, failed attempts and a suggested
review order. The [progress log](research/PROGRESS.md) records the session.

[Historical AI draft](research/initial/Proof.md) ·
[Independent audit and reproduction](research/audit/README.md) ·
[Related work](research/literature.md)
