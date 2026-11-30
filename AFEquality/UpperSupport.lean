/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.UpperAreaComparison
import AFEquality.FacePatches
import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-! The power comparison from the local tube estimate to the upper bound for
the support of a mixed area measure. -/
noncomputable section
namespace AFEquality
open Set MeasureTheory
open scoped NNReal
variable {m : ℕ}
theorem measure_null_of_power_comparison {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (E : ℝ≥0 → FiniteMeasure X) (A : Set X) (p : ℕ)
    (lower : ∀ t : ℝ≥0, t^p • ν ≤ (E t : Measure X)) {M : ℝ}
    (estimate : ∀ t : ℝ≥0, 0 < t → t ≤ 1 → (E t : Measure X).real A ≤ M*(t:ℝ)^(p+1)) :
    ν A = 0 := by
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  apply le_antisymm _ ENNReal.toReal_nonneg
  by_contra! hp
  obtain ⟨d,hd,hd'⟩ := exists_pos_mul_lt hp |M|
  let t : ℝ≥0 := ⟨min 1 d, le_of_lt (lt_min zero_lt_one hd)⟩
  have ht : 0 < (t:ℝ) := lt_min zero_lt_one hd
  have ht₁ : t ≤ 1 := by change min (1:ℝ) d ≤ 1; exact min_le_left _ _
  have ht₂ : (t:ℝ) ≤ d := min_le_right _ _
  have he := lower t A
  have hr := ENNReal.toReal_mono (measure_ne_top _ _) he
  change (t^p • ν).real A ≤ _ at hr
  rw [measureReal_nnreal_smul_apply,NNReal.coe_pow] at hr
  have hc := hr.trans (estimate t ht ht₁)
  rw [pow_succ] at hc
  have hle : ν.real A ≤ M*(t:ℝ) := by
    apply le_of_mul_le_mul_left _ (pow_pos ht p)
    linarith only [hc]
  have hb := mul_le_mul_of_nonneg_right (le_abs_self M) ht.le
  exact (hle.trans (hb.trans (mul_le_mul_of_nonneg_left ht₂ (abs_nonneg M)))).not_gt hd'

variable (μ : (Fin (m+1) → Body (m+2)) → Measure (Sphere (m+2)))
variable (area : ∀ C, IsMixedAreaMeasure C (μ C))
include area

theorem mixedArea_null_of_tube_estimate (C : Fin (m+1) → Body (m+2))
    (I : Finset (Fin (m+1))) (A : Set (Sphere (m+2))) {M : ℝ}
    (estimate : ∀ t : ℝ≥0, 0 < t → t ≤ 1 →
      (μ (fun _ => groupSum C I + t • (groupSum C Iᶜ + ballBody _))).real A ≤
        M*(t:ℝ)^(Iᶜ.card+1)) : μ C A = 0 := by
  letI : IsFiniteMeasure (μ C) := (area C).1
  let D := fun (t : ℝ≥0) (_ : Fin (m+1)) => groupSum C I + t • (groupSum C Iᶜ + ballBody _)
  let E (t : ℝ≥0) : FiniteMeasure (Sphere (m+2)) := ⟨μ (D t),(area (D t)).1⟩
  exact measure_null_of_power_comparison (μ C) E A Iᶜ.card
    (mixedArea_thickened_domination μ area C I) estimate

/-- For every deficient subfamily, it suffices to cover its exceptional
directions by countably many closed face patches satisfying the diagonal
tube bound. The resulting exceptional set is Borel and mixed-area null. -/
theorem upper_support_from_face_patches (C : Fin (m+1) → Body (m+2))
    (patch : Finset (Fin (m+1)) → ℕ → Set (Space (m+2)))
    (closed : ∀ I j, IsClosed (patch I j))
    (cover : ∀ (I : Finset (Fin (m+1))) (u : Sphere (m+2)), I.Nonempty →
      Module.finrank ℝ (Submodule.span ℝ (faceNormalCone (groupSum C I) u.val))ᗮ < I.card →
      ∃ j, u ∈ facePatch (groupSum C I) (patch I j))
    (estimate : ∀ (I : Finset (Fin (m+1))) (j : ℕ), I.Nonempty → ∃ M : ℝ, ∀ t : ℝ≥0, 0 < t → t ≤ 1 →
      (μ (fun _ => groupSum C I + t • (groupSum C Iᶜ + ballBody _))).real
        (facePatch (groupSum C I) (patch I j)) ≤ M*(t:ℝ)^(Iᶜ.card+1)) :
    (∃ N : Set (Sphere (m+2)), MeasurableSet N ∧ μ C N = 0 ∧ (exposedDirections C)ᶜ ⊆ N) ∧
    (μ C).support ⊆ closure (exposedDirections C) ∧
    closure (exposedDirections C) ⊆ closure (extremeDirections C) := by
  classical
  let S := {I : Finset (Fin (m+1)) // I.Nonempty}
  let A := fun (I : S) (j : ℕ) => facePatch (groupSum C I.val) (patch I.val j)
  let N := ⋃ (I : S) (j : ℕ), A I j
  have meas : MeasurableSet N := MeasurableSet.iUnion fun I => MeasurableSet.iUnion
    fun j => (isGδ_facePatch _ (closed I.val j)).measurableSet
  have null : μ C N = 0 := measure_iUnion_null_iff.mpr fun I =>
    measure_iUnion_null_iff.mpr fun j => by
      obtain ⟨M,hM⟩ := estimate I.val j I.property
      exact mixedArea_null_of_tube_estimate μ area C I.val (A I j) hM
  have covers : (exposedDirections C)ᶜ ⊆ N := by
    intro u hu
    change ¬ ∀ I : Finset (Fin (m+1)), I.Nonempty → I.card ≤ _ at hu
    push Not at hu
    obtain ⟨I,hi,hbad⟩ := hu
    obtain ⟨j,hj⟩ := cover I u hi hbad
    exact mem_iUnion.mpr ⟨⟨I,hi⟩,mem_iUnion.mpr ⟨j,hj⟩⟩
  exact ⟨⟨N,meas,null,covers⟩,upper_support_of_null_exception C (μ C) null covers⟩

end AFEquality
