/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import CollatzPosDens.Attr
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

/-!
# The histogram constant `𝓗_hist`

The histogram constant `𝓗_hist`, written `Hhist`, is the rational number `360`. It is an integer
upper bound for the rational number `(97/128) · (37474/79) = 1817489/5056 = 359.47…`.

## Main definitions

* `CollatzPosDens.Hhist`: the histogram constant `360 ∈ ℚ`.

## Main results

* `CollatzPosDens.Hhist_def`: `𝓗_hist = 360`.
* `CollatzPosDens.Hhist_pos`: `0 < 𝓗_hist`.
* `CollatzPosDens.Hhist_cast`: the real cast of `𝓗_hist` is `360`.
-/

@[expose] public section

namespace CollatzPosDens

/-- The histogram constant `𝓗_hist := 360 ∈ ℚ`. -/
@[collatz_pos_dens "def_ph_Hhist"]
def Hhist : ℚ := 360

/-- The defining value `𝓗_hist = 360`. -/
theorem Hhist_def : Hhist = 360 := rfl

/-- The histogram constant is positive. -/
theorem Hhist_pos : 0 < Hhist := by
  norm_num [Hhist]

/-- The real cast of the histogram constant. -/
@[simp]
theorem Hhist_cast : ((Hhist : ℚ) : ℝ) = 360 := by
  norm_num [Hhist]

end CollatzPosDens
