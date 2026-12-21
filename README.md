# Rotating cuts and the length of Collatz cycles: the Lean deduction

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-21-000057.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000057) · Paper: [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25468478.svg)](https://doi.org/10.5281/zenodo.25468478)

This repository holds the Lean 4 proof of the deduction in the paper
"A rotating-cut method and a new lower bound for the length of Collatz cycles"
by P. Levchenko (2026), [doi:10.5281/zenodo.25468478](https://doi.org/10.5281/zenodo.25468478).
The paper, its code and the original Lean files are in
[pml777/collatz-cycle-bound](https://github.com/pml777/collatz-cycle-bound)
(tag `v1.0`, folder `lean/`). This repository ports those files to Lean
v4.37.1 and Mathlib v4.37.1 with the module system, and adds the
record-row corollary `third_grid_bounds`.

## What is proved

`T` is the shortcut Collatz map, `T n = n / 2` for even `n` and
`(3n + 1) / 2` for odd `n`, and `count p x` is the number of odd terms
among `x, T x, …, T^[p-1] x`. A `Grid` is the data of one application of
the method: a floor `D`, a row `(q, h)` with `h < q`, a scale `W`, a
level `K`, a horizon `L` and cuts `b j` for `j < q`, together with the band
condition and the paper's two finite tests (Test 1 is the field `high`,
Test 2 the field `low`).

* `Collatz.RotatingCut.floor`: if the orbit of `x` stays at or above `D`
  through step `p + L` and `x ≤ T^[p] x`, then `p * h ≤ q * count p x`.
  This is the integer form of the paper's Theorem 1.
* `Collatz.RotatingCut.cycle_bounds`: for a cycle `T^[n] x = x` that stays at
  or above `D`, `n * h ≤ q * count n x`. If moreover `q * H = h * P + 1` and
  `count n x * P < n * H`, then `q ≤ n` and `h ≤ count n x`.
* `Collatz.RotatingCut.third_grid_bounds`: the case of the paper's record row,
  `q = 2605281674813`, `h = 1643749725074`, `P = 1193652440098`,
  `H = 753110839881`.

The statements are in [Challenge.lean](Challenge.lean), with a docstring for
every definition and theorem. The proofs are in
[RotatingCut/Step.lean](RotatingCut/Step.lean) and
[RotatingCut/Cycle.lean](RotatingCut/Cycle.lean). They use only the axioms
`propext`, `Classical.choice` and `Quot.sound`, with no `sorry` and no
`native_decide`.

## What is not proved here

The paper's corollary, that every nontrivial positive Collatz cycle has at
least 1,643,749,725,074 odd terms and 2,605,281,674,813 shortcut steps, needs
three inputs that this formalization takes as hypotheses:

1. **The two tests for the record grid** (`G : Grid …`). The paper checks them
   by computation, with external programs in
   [pml777/collatz-cycle-bound](https://github.com/pml777/collatz-cycle-bound).
2. **The floor** (hypothesis `a`). A nontrivial cycle stays at or above
   `D = 2^71` by the convergence verification below `2^71` in D. Barina,
   *Improved verification limit for the convergence of the Collatz
   conjecture*, J. Supercomputing 81 (2025) 810,
   [doi:10.1007/s11227-025-07337-0](https://doi.org/10.1007/s11227-025-07337-0).
3. **The logarithm bound** (hypothesis `high`). For a positive cycle with `n`
   steps and `k` odd terms, `3^k < 2^n`. Together with the rational bound
   `log 2 / log 3 < H / P`, this gives `k * P < n * H`.

So this repository certifies the deduction from those inputs, not the
computations themselves.

## Build

With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
```

## How it was made

The author directed the work and takes responsibility for it. AI agents
working under the author's direction wrote the original Lean files together
with the paper. An AI agent ported them to the module system, added
`third_grid_bounds`, and wrote the docstrings, this README and
`formalization.yaml`. Separate AI agents rebuilt the original files and
checked their axioms. No human expert has reviewed the formalization.

## Licence

MIT, see [LICENSE](LICENSE).
