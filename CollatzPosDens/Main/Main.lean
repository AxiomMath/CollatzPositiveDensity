/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import CollatzPosDens.Attr
public import CollatzPosDens.Definitions
public import CollatzPosDens.Main.MainJoint

/-!
# The explicit density theorem

For every natural number `N`, at least `⌊c_ch · N⌋₊` of the integers `n ∈ {0, …, N - 1}` reach
`1` within `⌊10.46 log n⌋₊` Collatz steps, where `c_ch = 1 / 2 ^ 2 ^ 2 ^ 146` (`collatzDensity`).

This is a corollary of the joint density theorem
`positive_density_collatz_and_collatzAccel_reaches_one`: the set counted there is contained in
the set counted here, since each of its elements satisfies the conjunct
`ReachWithin collatz 1 n ⌊10.46 log n⌋₊`, so its cardinality is at most the cardinality here.

## Main results

* `positive_density_collatz_reaches_one`: the challenge statement.

## References

* [Mazur, *Explicit Positive-Density Collatz Convergence in Logarithmic Time*][mazur2026],
  Theorem 1.1.
-/

@[expose] public section

open Finset

/-- Strict dominance of the sharpened density constant over the baseline constant:
`1 / 2^2^2^163 < 1 / 2^2^2^146`. -/
theorem collatzDensity_lt_e146 : collatzDensity < collatzDensityE146 :=
  CollatzPosDens.collatzDensity_lt_e146

/-- Strengthened explicit density theorem (`E_tow = 146`), ordinary clock: for every `N`, at least
`⌊c₁₄₆ N⌋` of the `n < N` reach `1` in at most `⌊10.46 log n⌋` Collatz steps. -/
theorem positive_density_collatz_reaches_one_e146 (N : ℕ) :
    ⌊collatzDensityE146 * N⌋₊ ≤
      #{n ∈ range N | ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊} :=
  (positive_density_collatz_and_collatzAccel_reaches_one_e146 N).trans <| by
    gcongr with n _
    exact fun h => h.2.1

/-- **The explicit density theorem**, ordinary clock: for every `N`, at least `⌊c N⌋` of the
`n < N` reach `1` in at most `⌊10.46 log n⌋` Collatz steps. A direct corollary of the joint theorem
`positive_density_collatz_and_collatzAccel_reaches_one`. -/
@[collatz_pos_dens "thm_main"]
theorem positive_density_collatz_reaches_one (N : ℕ) :
    ⌊collatzDensity * N⌋₊ ≤ #{n ∈ range N | ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊} :=
  (positive_density_collatz_and_collatzAccel_reaches_one N).trans <| by
    gcongr with n _
    exact fun h => h.2.1
