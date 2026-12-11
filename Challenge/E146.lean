module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The strengthened E146 challenge file, written by humans

This standalone challenge file certifies the sharpened `E_tow = 146` explicit density statements
and the strict dominance `1 / 2^2^2^163 < 1 / 2^2^2^146`, leaving `Challenge/Basic.lean`
completely unchanged from upstream.
-/

@[expose] public section

open Finset

/-- The Collatz map: `n ↦ n / 2` for even `n`, and `n ↦ 3n + 1` for odd `n`. -/
def collatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The orbit of `f` starting from `n` reaches target within `steps` steps. -/
@[reducible]
def ReachWithin {α : Type*} (f : α → α) (target n : α) (steps : ℕ) : Prop :=
  ∃ r ≤ steps, f^[r] n = target

/-- The density constant `c = 1 / 2^2^2^163`. -/
def collatzDensity : ℚ :=
  1 / 2 ^ 2 ^ 2 ^ 163

section with_accel

/-- Accelerated Collatz map, aka Syracuse map. Sends odd `n` to `3n + 1` divided by the highest
power of 2 that divides `3n + 1`. -/
def collatzAccel (n : ℕ) : ℕ :=
  (3 * n + 1) / 2 ^ padicValNat 2 (3 * n + 1)

end with_accel

section generalized

/-- The density constant `c = 1 / (t^(25/11) * 2^2^2^163)`. -/
noncomputable def collatzDensityDep (t : ℕ) : ℝ :=
  1 / (t ^ (25 / 11 : ℝ) * 2 ^ 2 ^ 2 ^ 163)

end generalized

section sharpened_e146

/-- The sharpened density constant `c₁₄₆ = 1 / 2^2^2^146`. -/
def collatzDensityE146 : ℚ :=
  1 / 2 ^ 2 ^ 2 ^ 146

/-- The sharpened endpoint density constant `c₁₄₆(t) = 1 / (t^(25/11) * 2^2^2^146)`. -/
noncomputable def collatzDensityDepE146 (t : ℕ) : ℝ :=
  1 / (t ^ (25 / 11 : ℝ) * 2 ^ 2 ^ 2 ^ 146)

end sharpened_e146

/-- Strict dominance of the sharpened density constant over the baseline constant:
`1 / 2^2^2^163 < 1 / 2^2^2^146`. -/
theorem collatzDensity_lt_e146 : collatzDensity < collatzDensityE146 :=
  sorry

/-- Strengthened explicit density theorem (`E_tow = 146`), ordinary clock: for every `N`, at least
`⌊c₁₄₆ N⌋` of the `n < N` reach `1` in at most `⌊10.46 log n⌋` Collatz steps. -/
theorem positive_density_collatz_reaches_one_e146 (N : ℕ) :
    ⌊collatzDensityE146 * N⌋₊ ≤
      #{n ∈ range N | ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊} :=
  sorry

/-- Strengthened explicit density theorem (`E_tow = 146`), both clocks at once: for every `N`, at
least `⌊c₁₄₆ N⌋` of odd starting values `n < N` reach `1` in at most `⌊10.46 log n⌋` Collatz steps
and in at most `⌊3.4881 log n⌋` accelerated Collatz steps. -/
theorem positive_density_collatz_and_collatzAccel_reaches_one_e146 (N : ℕ) :
    ⌊collatzDensityE146 * N⌋₊ ≤
    #{n ∈ range N | Odd n ∧ ReachWithin collatz 1 n ⌊(10.46 : ℝ) * Real.log n⌋₊ ∧
      ReachWithin collatzAccel 1 n ⌊(3.4881 : ℝ) * Real.log n⌋₊} :=
  sorry

/-- Strengthened generalized explicit density theorem (`E_tow = 146`), both clocks at once:
for any `t` coprime to `6`, for every `N`, at least `⌊c₁₄₆(t) N⌋` of odd starting values `n < N`
reach `t` in at most `⌊10.46 log (n/t)⌋` Collatz steps and
in at most `⌊3.4881 log (n/t)⌋` accelerated Collatz steps. -/
theorem positive_density_collatz_and_collatzAccel_reaches_of_coprime_six_e146
    {t : ℕ} (ht : t.Coprime 6) (N : ℕ) :
    ⌊collatzDensityDepE146 t * N⌋₊ ≤
    #{n ∈ range N | Odd n ∧ ReachWithin collatz t n ⌊(10.46 : ℝ) * Real.log (n / t)⌋₊ ∧
      ReachWithin collatzAccel t n ⌊(3.4881 : ℝ) * Real.log (n / t)⌋₊} :=
  sorry

/-- Strengthened generalized explicit density theorem (`E_tow = 146`), even targets permitted:
for any `t` not divisible by `3`, for every `N`,
at least `⌊c₁₄₆(t) N⌋` of odd starting values `n < N`
reach `t` in at most `⌊10.46 log (n/t)⌋` Collatz steps and
reach the odd part of `t` in at most `⌊3.4881 log (n/t)⌋` accelerated Collatz steps. -/
theorem positive_density_collatz_and_collatzAccel_reaches_of_not_three_dvd_e146
    {t : ℕ} (ht : ¬3 ∣ t) (N : ℕ) :
    ⌊collatzDensityDepE146 t * N⌋₊ ≤
    #{n ∈ range N | Odd n ∧ ReachWithin collatz t n ⌊(10.46 : ℝ) * Real.log (n / t)⌋₊ ∧
      ReachWithin collatzAccel (t / 2 ^ padicValNat 2 t) n ⌊(3.4881 : ℝ) * Real.log (n / t)⌋₊} :=
  sorry
