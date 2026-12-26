# Lean project

Use Lean 4.28.0 with the external
[RelaxedCollatz project](https://github.com/Leeham06972452/relaxed-collatz-conjecture/tree/c647b37ea852839c70535d32f80eba1755bf1cbe/lean)
at revision `c647b37ea852839c70535d32f80eba1755bf1cbe`.
Build that project first in a separate checkout following its README, retaining
its pinned Lake dependencies. This cloud environment already supplies those
artifacts. Set `RELAXED_COLLATZ_UPSTREAM` to the checkout root, then run here

```sh
sh setup-lean.sh
sh lean-certificates.sh
lake --no-cache build
```

`setup-lean.sh` checks the revision and links the external checkout and its
existing dependencies. No upstream files are vendored. Avoid `lake clean` or
updating shared dependencies through the links. The external library uses
`native_decide` for its own certificate in `RelaxedCollatz.Verified`, which
requires trust in Lean's native compiler and runtime.
