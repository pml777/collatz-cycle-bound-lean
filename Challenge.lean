module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Rotating cuts and the length of Collatz cycles

This file states the results. The proofs are in `RotatingCut/Step.lean` and
`RotatingCut/Cycle.lean`, and `Solution.lean` imports them.

`T` is the shortcut Collatz map on the natural numbers and `count p x` is
the number of odd terms among `x, T x, …, T^[p-1] x`. A `Grid` packages the
data of one application of the method of the paper "A rotating-cut method and
a new lower bound for the length of Collatz cycles" (P. Levchenko, 2026,
https://doi.org/10.5281/zenodo.25468478): a floor `D`, a row `(q, h)` with
`h < q`, a scale `W`, a level `K`, a horizon `L`, and `q` cuts `b 0, …,
b (q-1)`. Its fields are the band condition and the two finite tests of the
paper. They are hypotheses here: for the record grid they were checked by
external programs, not in Lean.

The results are:

* `floor`: if the orbit of `x` stays at or above `D` through step `p + L` and
  `x ≤ T^[p] x`, then `p * h ≤ q * count p x` (the integer form of the paper's
  Theorem 1).
* `cycle_bounds`: for a cycle of `T` that stays at or above `D`, the same
  inequality holds, and if moreover `q * H = h * P + 1` and
  `count n x * P < n * H`, then `q ≤ n` and `h ≤ count n x`.
* `third_grid_bounds`: the case of the paper's record row,
  `q = 2605281674813`, `h = 1643749725074`, `P = 1193652440098`,
  `H = 753110839881`.

Not formalized here, and supplied by the hypotheses:

* the band condition and Tests 1 and 2 for the paper's cuts (`G : Grid …`),
  which the paper checks by computation;
* that a nontrivial cycle stays at or above `D = 2^71` (hypothesis `a`), which
  follows from Barina's convergence verification below `2^71`;
* the strict inequality `count n x * P < n * H` (hypothesis `high`), which
  follows from `3^k < 2^t` for a positive cycle with `t` steps and `k` odd
  terms and from the rational bound `log 2 / log 3 < H / P`.
-/

@[expose] public section

namespace Collatz.RotatingCut

/-- The shortcut Collatz map: `n / 2` for even `n` and `(3n + 1) / 2` for odd
`n`. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3*n+1)/2

/-- `borrow h j` is `1` if `j < h` and `0` otherwise: the carry when the cut
index `j` is rotated back by `h` positions. -/
def borrow (h j : ℕ) := if j < h then 1 else 0

/-- `other q h j` is the cut index `j - h` taken modulo `q`, for `j, h < q`:
the index that cut `j` rotates to after one step. -/
def other (q h j : ℕ) := if j < h then q+j-h else j-h

/-- `count p x` is the number of odd terms among `x, T x, …, T^[p-1] x`. -/
def count : ℕ → ℕ → ℕ
  | 0, _ => 0
  | p+1, x => x%2 + count p (T x)

/-- One application of the rotating-cut method, with floor `D`, row `(q, h)`,
scale `W`, level `K`, horizon `L` and cuts `b j` for `j < q`. The cut `j` at
level `k` is the bound `W * (4x + 1) ≤ 3^k * b j`. -/
structure Grid (q h D W K L : ℕ) (b : ℕ → ℕ) : Prop where
  /-- The floor is positive. -/
  positive : 0 < D
  /-- The scale is positive. -/
  scale : 0 < W
  /-- The rotation is less than the number of cuts. -/
  slope : h < q
  /-- The band condition: every cut lies in `[4DW, 12DW)`. -/
  band : ∀ j<q, 4*D*W ≤ b j ∧ b j < 12*D*W
  /-- Test 1: one inequality per cut, which covers all levels `k ≥ K`. -/
  high : ∀ j<q, 3^K*(3^(borrow h j)*b j) + 3^(borrow h j)*W ≤
                  3^K*(2*b (other q h j))
  /-- Test 2: at the lower levels `k < K`, every `x ≥ D` that satisfies cut `j`
  at level `k` but crosses the rotated cut falls below `D` within `L` steps. -/
  low : ∀ j<q, ∀ k<K, ∀ x : ℕ, D≤x → W*(4*x+1)≤3^k*b j →
          3^k*b (other q h j)<3^(borrow h j)*W*(2*x+1) →
          ∃ t≤L, T^[t] x < D

/-- The step inequality summed along an orbit (the integer form of Theorem 1
of the paper): if the orbit of `x` stays at or above `D` through step `p + L`
and does not end below its start, then `p * h ≤ q * count p x`. -/
theorem floor {q h D W K L : ℕ} {b : ℕ → ℕ} (G : Grid q h D W K L b) {p x : ℕ}
    (a : ∀ t≤p+L, D≤T^[t] x) (noDrop : x≤T^[p] x) :
    p*h≤q*count p x := by
  sorry

/-- Cycle bounds: for a cycle `T^[n] x = x` that stays at or above `D`,
`n * h ≤ q * count n x`. If moreover `(q, h)` and `(P, H)` are Farey
neighbours, `q * H = h * P + 1`, and `count n x * P < n * H`, then the cycle
has at least `q` steps and at least `h` odd terms. -/
theorem cycle_bounds {q h D W K L P H n x : ℕ} {b : ℕ → ℕ}
    (G : Grid q h D W K L b) (det : q*H=h*P+1)
    (a : ∀ t, D≤T^[t] x) (loop : T^[n] x=x)
    (high : count n x*P<n*H) :
    n*h≤q*count n x ∧ q≤n ∧ h≤count n x := by
  sorry

/-- The record grid of the paper: if a grid with `q = 2605281674813` and
`h = 1643749725074` passes the band condition and both tests at floor `D`,
then every cycle of `T` that stays at or above `D` and satisfies
`count n x * 1193652440098 < n * 753110839881` has at least
`2605281674813` steps and at least `1643749725074` odd terms. -/
theorem third_grid_bounds {D W K L : ℕ} {b : ℕ → ℕ}
    (G : Grid 2605281674813 1643749725074 D W K L b) {n x : ℕ}
    (a : ∀ t, D ≤ T^[t] x) (loop : T^[n] x = x)
    (high : count n x * 1193652440098 < n * 753110839881) :
    2605281674813 ≤ n ∧ 1643749725074 ≤ count n x := by
  sorry

end Collatz.RotatingCut

end
