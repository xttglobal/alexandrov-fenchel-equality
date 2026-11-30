/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BallRepeatedSupport
import AFEquality.CapLocalRealization

/-! Euclidean balls about the chart origin are spherical caps. Null mixed
mass on an open chart region is equivalent to null canonical area there. -/

noncomputable section
namespace AFEquality.Extrusion
open Set Metric MeasureTheory
open scoped RealInnerProductSpace NNReal ENNReal

def capThreshold (r : ℝ) := (Real.sqrt (1+r^2))⁻¹

theorem capThreshold_pos (r : ℝ) : 0 < capThreshold r := by unfold capThreshold; positivity

theorem capThreshold_strictAnti {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    capThreshold b < capThreshold a := by
  apply (inv_lt_inv₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))).mpr
  apply Real.sqrt_lt_sqrt (by positivity)
  nlinarith [sq_lt_sq' (by linarith : -b < a) h]

theorem norm_chartVector {n : ℕ} (i : Fin (n+1)) (x : Space n) :
    ‖chartVector i x‖ = Real.sqrt (1+‖x‖^2) := by
  rw [← Real.sqrt_sq (norm_nonneg (chartVector i x))]
  congr 1
  rw [← real_inner_self_eq_norm_sq,inner_chartVector,chartVector_drop,chartVector]
  simp [insertZero,real_inner_self_eq_norm_sq,add_comm]

theorem cap_coordinate {n : ℕ} (i : Fin (n+1)) (x : Space n) :
    -(gnomonic i x).val i = capThreshold ‖x‖ := by
  rw [gnomonic_coordinate,neg_neg,norm_chartVector,capThreshold]

theorem chartVector_inv_pos {n : ℕ} (i : Fin (n+1)) (x : Space n) : 0 < ‖chartVector i x‖⁻¹ := by
  rw [norm_chartVector]
  positivity

theorem pole_inner {n : ℕ} (i : Fin (n+1)) (w : Sphere (n+1)) :
    ⟪w.val,(gnomonic i 0).val⟫ = -w.val i := by
  simp [gnomonic,chartVector,real_inner_smul_right,inner_neg_right,EuclideanSpace.inner_single_right]

theorem gnomonic_ball_cap {n : ℕ} (i : Fin (n+1)) {r : ℝ} (hr : 0 < r) :
    gnomonic i '' ball 0 r = {w | capThreshold r < ⟪w.val,(gnomonic i 0).val⟫} := by
  ext w
  constructor
  · rintro ⟨x,hx,rfl⟩
    change capThreshold r < _
    rw [pole_inner,cap_coordinate]
    exact capThreshold_strictAnti (norm_nonneg _) (mem_ball_zero_iff.mp hx)
  · intro h
    change capThreshold r < _ at h
    rw [pole_inner] at h
    have neg : w.val i < 0 := by linarith [capThreshold_pos r]
    have eq := gnomonic_chartInverse i w neg
    refine ⟨chartInverse i w,mem_ball_zero_iff.mpr ?_,eq⟩
    by_contra! high
    have hle : capThreshold ‖chartInverse i w‖ ≤ capThreshold r := by
      rcases high.eq_or_lt with he | ht
      · rw [he]
      · exact (capThreshold_strictAnti hr.le ht).le
    rw [← cap_coordinate i,eq] at hle
    linarith

theorem sphereSupport_gnomonic {n : ℕ} (i : Fin (n+1)) (K : Body (n+1)) (x : Space n) :
    sphereSupport K (gnomonic i x) = ‖chartVector i x‖⁻¹ * chartFunction i K x :=
  h_smul_normal K _ (inv_nonneg.mpr (norm_nonneg _))

theorem chartWeighted_null_iff {m : ℕ} (i : Fin (m+2)) (μ : FiniteMeasure (Sphere (m+2)))
    (D : Set (Space (m+1))) : (chartWeightedMeasure i μ : Measure _) (gnomonic i '' D)=0 ↔
      (μ : Measure _) (gnomonic i '' D) = 0 := by
  let f (w : Sphere (m+2)) : ℝ≥0∞ := chartWeight i w
  change μ.toMeasure.withDensity f (gnomonic i '' D) = 0 ↔ μ.toMeasure (gnomonic i '' D) = 0
  rw [withDensity_apply_eq_zero (show Measurable f from (chartWeight i).continuous.measurable.coe_nnreal_ennreal)]
  have eq : {w | f w ≠ 0} ∩ gnomonic i '' D = gnomonic i '' D := by
    apply inter_eq_right.mpr
    rintro _ ⟨x,_,rfl⟩
    change (((-(gnomonic i x).val i).toNNReal : ℝ≥0) : ℝ≥0∞) ≠ 0
    rw [cap_coordinate]
    exact_mod_cast (Real.toNNReal_pos.mpr (capThreshold_pos ‖x‖)).ne'
  rw [eq]

theorem mixed_chart_null_iff {m : ℕ} (i : Fin (m+2)) (C : Fin (m+1) → Body (m+2))
    {D : Set (Space (m+1))} (hd : IsOpen D) :
    mixedMongeAmpereMass univ D (fun j => chartFunction i (C j)) = 0 ↔
      (mixedAreaMeasure C : Measure _) (gnomonic i '' D) = 0 := by
  rw [mixed_chart_measure_open i C hd,measureReal_eq_zero_iff,chartWeighted_null_iff]

end AFEquality.Extrusion
