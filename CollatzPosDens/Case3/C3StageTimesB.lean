/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import CollatzPosDens.Attr
public import CollatzPosDens.Case3.C3StageTimes
public import CollatzPosDens.Transfer.S02ScheduleValues
public import CollatzPosDens.Transfer.S02HSchedule
public import CollatzPosDens.Transfer.S02TraceIndex

/-!
# The stage deadlines of the bootstrap set

At the bootstrap index `b`, with gap threshold `G = 6144` and run length `d = 5`, the first
four stage deadlines are
```
(𝔱^{6144,5}_0(b), 𝔱^{6144,5}_1(b), 𝔱^{6144,5}_2(b), 𝔱^{6144,5}_3(b)) =
  (169, 1405267, 45828983, 5678716252).
```
The clearance time is `h^st_6144(b) = 1536 + 168 + 1 = 1705`, and the schedule positions are
`(p_0(b), p_1(b), p_2(b), p_3(b), p_4(b)) = (169, 25318, 1423596, 45840492, 5678720941)`,
with interval sizes `S_1(b) = 11646740`, `S_2(b) = 370135220`, `S_3(b) = 46940664832`.

## Main results

* `CollatzPosDens.trStageTime_b_values`: the four deadlines `(169, 1405267, 45828983, 5678716252)`.

## References

* [Mazur, *Explicit Positive-Density Collatz Convergence in Logarithmic Time*][mazur2026]
-/

@[expose] public section

namespace CollatzPosDens

/-- The schedule positions `p_0(b), …, p_4(b)`. -/
private theorem schedule_b_values_stageTimes :
    schedule .b 0 = 169 ∧ schedule .b 1 = 25318 ∧ schedule .b 2 = 1423596 ∧
      schedule .b 3 = 45840492 ∧ schedule .b 4 = 5678720941 := by
  have h := schedule_values_b
  simp only [rStar_b, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ,
    List.cons.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- The interval sizes `S_1(b)`, `S_2(b)`, `S_3(b)`. -/
private theorem sStar_b_values_stageTimes :
    sStar .b 1 = 11646740 ∧ sStar .b 2 = 370135220 ∧ sStar .b 3 = 46940664832 := by
  have h := sStar_values_b
  simp only [rStar_b, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ,
    List.cons.injEq] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- `𝔤_b(6989) = 1405267`, the trace index of `6989` being `1`. -/
private theorem recipeMap_b_6989 : recipeMap .b 6989 = 1405267 := by
  obtain ⟨h0, h1, -, -, h4⟩ := schedule_b_values_stageTimes
  have hidx : traceIndex .b 6989 = 1 := by
    rw [traceIndex_eq_iff .b (by rw [rStar_b, h4]; norm_num)]
    refine ⟨by rw [rStar_b]; norm_num, by rw [h1]; norm_num, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    rw [h0]; norm_num
  rw [recipeMap_b_eq, windowLength_b_eq_div, betaStar_def, hidx,
    sStar_b_values_stageTimes.1]

/-- `𝔤_b(1412087) = 45828983`, the trace index of `1412087` being `2`. -/
private theorem recipeMap_b_1412087 : recipeMap .b 1412087 = 45828983 := by
  obtain ⟨h0, h1, h2, -, h4⟩ := schedule_b_values_stageTimes
  have hidx : traceIndex .b 1412087 = 2 := by
    rw [traceIndex_eq_iff .b (by rw [rStar_b, h4]; norm_num)]
    refine ⟨by rw [rStar_b]; norm_num, by rw [h2]; norm_num, fun j hj => ?_⟩
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  rw [recipeMap_b_eq, windowLength_b_eq_div, betaStar_def, hidx,
    sStar_b_values_stageTimes.2.1]

/-- `𝔤_b(45835803) = 5678716252`, the trace index of `45835803` being `3`. -/
private theorem recipeMap_b_45835803 : recipeMap .b 45835803 = 5678716252 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := schedule_b_values_stageTimes
  have hidx : traceIndex .b 45835803 = 3 := by
    rw [traceIndex_eq_iff .b (by rw [rStar_b, h4]; norm_num)]
    refine ⟨by rw [rStar_b]; norm_num, by rw [h3]; norm_num, fun j hj => ?_⟩
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [h0]; norm_num
    · rw [h1]; norm_num
    · rw [h2]; norm_num
  rw [recipeMap_b_eq, windowLength_b_eq_div, betaStar_def, hidx,
    sStar_b_values_stageTimes.2.2]

/-- **The stage deadlines of the bootstrap set.**
`(𝔱^{6144,5}_0(b), 𝔱^{6144,5}_1(b), 𝔱^{6144,5}_2(b), 𝔱^{6144,5}_3(b)) =
  (169, 1405267, 45828983, 5678716252)`. -/
@[collatz_pos_dens "lem_c3_stage_times_b"]
theorem trStageTime_b_values :
    (trStageTime .b 6144 5 0, trStageTime .b 6144 5 1,
        trStageTime .b 6144 5 2, trStageTime .b 6144 5 3) =
      (169, 1405267, 45828983, 5678716252) := by
  have h0 : trStageTime .b 6144 5 0 = 169 := by
    rw [trStageTime_zero, schedule_b_values_stageTimes.1]
  have h1 : trStageTime .b 6144 5 1 = 1405267 := by
    rw [trStageTime_succ, h0, trStageMap_def, trStageHold_b_6144,
      show 169 + (5 - 1) * 1705 = 6989 by norm_num, recipeMap_b_6989]
    norm_num
  have h2 : trStageTime .b 6144 5 2 = 45828983 := by
    rw [trStageTime_succ, h1, trStageMap_def, trStageHold_b_6144,
      show 1405267 + (5 - 1) * 1705 = 1412087 by norm_num, recipeMap_b_1412087]
    norm_num
  have h3 : trStageTime .b 6144 5 3 = 5678716252 := by
    rw [trStageTime_succ, h2, trStageMap_def, trStageHold_b_6144,
      show 45828983 + (5 - 1) * 1705 = 45835803 by norm_num, recipeMap_b_45835803]
    norm_num
  rw [h0, h1, h2, h3]

end CollatzPosDens
