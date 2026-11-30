/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CapEnvelopeGap
import AFEquality.DiagonalSupport
import AFEquality.CapAreaComparison

/-! Enlarging the body near a normal whose chart has no nonzero
flat direction. The affine cap separator comes from the boundary envelope. -/

noncomputable section
namespace AFEquality.Extrusion
open Set Metric MeasureTheory
open scoped RealInnerProductSpace

private theorem inner_split {n : ℕ} (i : Fin (n+1)) (w z : Space (n+1)) :
    ⟪w,z⟫ = ⟪dropCoordinate i w,dropCoordinate i z⟫ + w i*z i := by
  have e : w=insertZero i (dropCoordinate i w)+EuclideanSpace.single i (w i) := by
    ext j
    rcases eq_or_ne j i with rfl | ne
    · simp [insertZero]
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ne
      simp [insertZero,dropCoordinate,Fin.succAbove_ne]
  conv_lhs => rw [e,inner_add_left,inner_insertZero,EuclideanSpace.inner_single_left]
  simp

/-- Linear separation on the chart boundary and at its center implies
strict separation in the opposite sense on every exterior sphere normal. -/
theorem cap_exterior_strict {n : ℕ} [NeZero n] (i : Fin (n+1)) (K : Body (n+1)) (a : Space (n+1))
    {r : ℝ} (hr : 0 < r) (gap : chartFunction i K 0 < ⟪chartVector i 0,a⟫)
    (bound : ∀ x ∈ Metric.sphere (0 : Space n) r, ⟪chartVector i x,a⟫ < chartFunction i K x)
    (w : Sphere (n+1)) (out : w ∉ gnomonic i '' ball 0 r) : ⟪w.val,a⟫ < h K w.val := by
  let d := dropCoordinate i w.val
  have outside : -r*w.val i ≤ ‖d‖ := by
    by_cases neg : w.val i < 0
    · have outside : chartInverse i w ∉ ball 0 r := fun h => out ⟨_,h,gnomonic_chartInverse i w neg⟩
      have inv : 0 < -w.val i := neg_pos.mpr neg
      rw [mem_ball,dist_zero_right,chartInverse,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr inv.le),
        ← div_eq_inv_mul,not_lt,le_div_iff₀ inv] at outside
      linarith
    · have := mul_nonneg hr.le (le_of_not_gt neg)
      linarith [norm_nonneg d]
  have center (z : Space (n+1)) (hz : z ∈ K) : a i < z i := by
    have le := le_support K (innerSL ℝ (chartVector i 0)) hz
    change ⟪chartVector i 0,z⟫ ≤ chartFunction i K 0 at le
    have st := le.trans_lt gap
    simpa only [inner_chartVector,inner_zero_left,zero_sub,neg_lt_neg_iff] using st
  by_cases dn : d=0
  · have wi : 0 < w.val i := by
      rw [dn,norm_zero] at outside
      by_contra! nonpos
      have zero : w.val i=0 := by nlinarith only [outside,nonpos,hr]
      have wn := inner_split i w.val w.val
      change ⟪w.val,w.val⟫ = ⟪d,d⟫+w.val i*w.val i at wn
      simp [dn,zero,real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp w.property] at wn
    obtain ⟨z,hz⟩ := K.nonempty
    apply lt_of_lt_of_le _ (le_support K (innerSL ℝ w.val) hz)
    change ⟪w.val,a⟫ < ⟪w.val,z⟫
    rw [inner_split i w.val a,inner_split i w.val z]
    change ⟪d,_⟫+_ < ⟪d,_⟫+_
    simpa [dn] using mul_lt_mul_of_pos_left (center z hz) wi
  · let s := r/‖d‖
    have nd := norm_pos_iff.mpr dn
    have sp : 0 < s := div_pos hr nd
    have bd : s • d ∈ Metric.sphere (0 : Space n) r := by
      rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg sp.le,div_mul_cancel₀ _ nd.ne']
    obtain ⟨z,hz,eq⟩ := exposedFace_nonempty K (chartVector i (s • d))
    have strict := bound _ bd
    change ⟪chartVector i (s • d),a⟫ < h K (chartVector i (s • d)) at strict
    rw [← eq,inner_chartVector,inner_chartVector,real_inner_smul_left,real_inner_smul_left] at strict
    have coeff : 0 ≤ 1+s*w.val i := by
      apply nonneg_of_mul_nonneg_left (b := ‖d‖) _ nd
      dsimp [s]
      field_simp
      linarith
    have zd := mul_nonneg coeff (sub_nonneg.mpr (center z hz).le)
    apply lt_of_lt_of_le _ (le_support K (innerSL ℝ w.val) hz)
    change ⟪w.val,a⟫ < ⟪w.val,z⟫
    rw [inner_split i w.val a,inner_split i w.val z]
    apply lt_of_mul_lt_mul_left (a := s) _ sp.le
    change s*(⟪d,_⟫+_) < s*(⟪d,_⟫+_)
    nlinarith only [strict,zd]

theorem exists_chart_affine_point {n : ℕ} (i : Fin (n+1)) (p : Space n →L[ℝ] ℝ) (b : ℝ) :
    ∃ a : Space (n+1), ∀ x, ⟪chartVector i x,a⟫=p x+b := by
  let a := insertZero i ((InnerProductSpace.toDual ℝ (Space n)).symm p) - EuclideanSpace.single i b
  have eval (x : Space n) : ⟪chartVector i x,a⟫=p x+b := by
    have drop : dropCoordinate i a = (InnerProductSpace.toDual ℝ (Space n)).symm p := by
      ext j
      simp [a,dropCoordinate,insertZero,Fin.succAbove_ne]
    have ai : a i = -b := by simp [a,insertZero]
    rw [inner_chartVector,drop,ai,sub_neg_eq_add,real_inner_comm,InnerProductSpace.toDual_symm_apply]
  exact ⟨a,eval⟩

theorem chart_cap_separating_point {n : ℕ} [NeZero n] (i : Fin (n+1)) (K : Body (n+1))
    (none : ∀ d ∈ symmetricFlatDirections (chartFunction i K) 0, d=0) {r : ℝ} (hr : 0 < r) :
    ∃ a : Space (n+1), chartFunction i K 0 < ⟪chartVector i 0,a⟫ ∧
      ∀ w : Sphere (n+1), w ∉ gnomonic i '' ball 0 r → ⟪w.val,a⟫ < h K w.val := by
  obtain ⟨p,b,gap,bd⟩ := exists_affine_cap_separator (convexOn_chartFunction i K) hr (mem_ball_self hr) none
  obtain ⟨a,eval⟩ := exists_chart_affine_point i p b
  refine ⟨a,(eval 0).symm ▸ gap,cap_exterior_strict i K a hr ((eval 0).symm ▸ gap) ?_⟩
  intro x hx
  rw [eval]
  exact bd x hx

end AFEquality.Extrusion
