# Quantitative relaxed Collatz

On the positive integers each $U(x)=3x+1$ costs one operation, as
does each $D(x)=x/2$ when $x$ is even. An **exception** is a $U$ at
an even input. Write $d(n,w)$ for the shortest path length and
$\tau(n)=d(n,1)$.

**Open here.** Is $\tau(n)=O(\log n)$ for all $n\ge2$?
We have neither a proof nor a counterexample. Let
$L=\log_2\max(n,w)$, with $3\nmid w$.

| Status | Result | Start here |
|---|---|---|
| Lean 4.28.0 | $d(n,w)\le C(\lfloor\log_2 n\rfloor^2+\lfloor\log_2 w\rfloor^2)$ | [Build, declarations and trust](LEAN.md) |
| Lean 4.28.0 | An equivalent extremal growth problem for uniform logarithmic cost | [Safety test](research/recurrence/safety.md) |
| Manuscript | $d(n,w)=O(L^2\ln\ln L/\ln L)$ for large $L$ | [Interpolation](research/recurrence/ladder.md), [improvement](research/recurrence/moment.md), [reverse](research/reverse/proof.md) |
| Manuscripts | Optimal speeds in natural density and the effect of exceptions | [Forward](research/speed/proof.md), [reverse](research/reverse/speed.md), [sparse budgets](research/recurrence/README.md) |
| Lean qualitative, manuscript quantitative | Signed $3x+c$ for $c$ prime to six | [Orbit criterion](research/reverse/universal.md) |

The proofs use the [external relaxed Collatz project at revision c647b37](https://github.com/Leeham06972452/relaxed-collatz-conjecture/tree/c647b37ea852839c70535d32f80eba1755bf1cbe).
The Lean development uses native evaluation for finite checks.
Manuscripts are research drafts. See [the handoff](research/HANDOFF.md)
for dependencies, conditional routes, failed attempts and a suggested
review order. The [progress log](research/PROGRESS.md) records the session.

[Historical AI draft](research/initial/Proof.md) ·
[Independent audit and reproduction](research/audit/README.md) ·
[Related work](research/literature.md)
