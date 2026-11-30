/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MeasureUniqueness

/-! Full support calculation with a singleton reference body, in all dimensions. -/

noncomputable section

namespace AFEquality

open Set MeasureTheory
open scoped RealInnerProductSpace

variable {n m : ℕ}

theorem touchingCone_point (v u : Space n) : touchingCone (pointBody v) u = univ := by
  have e (a : Space n) : exposedFace (pointBody v) a = {v} := by
    ext x
    change (x ∈ ({v} : Set (Space n)) ∧ _) ↔ x ∈ ({v} : Set (Space n))
    simp only [mem_singleton_iff, h_point]
    exact ⟨And.left, fun h => ⟨h, h ▸ rfl⟩⟩
  have hn : faceNormalCone (pointBody v) u = univ := by simp [faceNormalCone, e]
  apply eq_univ_of_forall
  intro x F hF
  have hE := hF.2.1
  rw [hn] at hE
  have hmem := hE.left_mem_of_mem_openSegment (mem_univ _) (mem_univ _) hF.2.2
    (mem_openSegment_add_sub (𝕜 := ℝ) u (x-u))
  simpa using hmem

theorem extremeDirections_point {C : Fin m → Body n} (i : Fin m) (v : Space n)
    (hi : C i = pointBody v) : extremeDirections C = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro u hu
  have h := hu {i} (Finset.singleton_nonempty i)
  simp [hi, touchingCone_point] at h

theorem mixedAreaMeasure_zero_of_point {C : Fin m → Body (m+1)} (i : Fin m) (v : Space (m+1))
    (hi : C i = pointBody v) : IsMixedAreaMeasure C 0 := by
  refine ⟨inferInstance, fun K => ?_⟩
  rw [mixedVolume_point i.succ v (by simpa using hi)]
  simp

theorem schneiderFor_point {C : Fin m → Body (m+1)} (i : Fin m) (v : Space (m+1))
    (hi : C i = pointBody v) : SchneiderFor C := by
  exact ⟨0, mixedAreaMeasure_zero_of_point i v hi, by simp [extremeDirections_point i v hi]⟩

end AFEquality
