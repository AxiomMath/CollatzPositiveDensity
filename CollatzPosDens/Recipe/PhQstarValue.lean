/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import CollatzPosDens.Attr
public import CollatzPosDens.Recipe.Qstar

/-!
# The value of the conductor

With the generation threshold `N_* = 9853`, the conductor `q_* = ⌈1668728 · (101/100)^{N_*}⌉` is
the 44-digit integer
$$d = 4739495631491326086 \cdot 10^{25}
  + 987235056234671117946540.$$
Indeed the two exact integer comparisons
`(d - 1) · 100^8667 < 1668728 · 101^8667 < d · 100^8667` give
`d - 1 < 1668728 · (101/100)^8667 < d`, so the ceiling is `d`.

## Main results

* `CollatzPosDens.conductor_value`: the decimal value of `q_*`.

## Implementation notes

The two integer comparisons are checked by kernel evaluation in `ℕ` of the 44-digit literal
against `101^8667` and `100^8667` (the kernel's natural-number arithmetic is accelerated by
GMP); no rational arithmetic is evaluated by the kernel.
-/

@[expose] public section

namespace CollatzPosDens

/-- The conductor `conductor` is the 44-digit integer
`q_* = 4739495631491326086 · 10^25 + 987235056234671117946540`. -/
@[collatz_pos_dens "lem_ph_qstar_value"]
theorem conductor_value :
    conductor = 4739495631491326086 * 10 ^ 25 +
      987235056234671117946540 := by
  rw [conductor_def, generationThreshold_def, Nat.ceil_eq_iff (by norm_num), div_pow,
    ← mul_div_assoc, lt_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor
  · exact_mod_cast (by decide +kernel :
      (4739495631491326086 * 10 ^ 25 +
        987235056234671117946540 - 1) * 100 ^ 8667 < 1668728 * 101 ^ 8667)
  · exact_mod_cast (by decide +kernel : 1668728 * 101 ^ 8667 ≤
      (4739495631491326086 * 10 ^ 25 +
        987235056234671117946540) * 100 ^ 8667)

end CollatzPosDens
