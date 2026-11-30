/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.HessianDensityWeights

/-! Local contraction of the canonical mixed Hessian against the second
derivative of a smooth test. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set MeasureTheory Metric
variable {m : ℕ} (W : MixedChartWindow (m+1)) (i : Fin (m+2)) (B : Fin m → W.Entry)

theorem actualHessian_continuous {f : Space (m+1) → ℝ} (h : ContDiff ℝ 2 f) : Continuous (actualHessian f) :=
  ((h.fderiv_right (m:=1) (by decide)).fderiv_right (m:=0) (by decide)).continuous

private theorem density_freeze {A : Space (m+1) → Bilinear (m+1)} (h : Continuous A)
    (x : Space (m+1)) {D : Set (Space (m+1))} (ms : MeasurableSet D) (sub : D ⊆ W.region)
    {ε : ℝ} (pos : 0 ≤ ε) (bound : ∀ y ∈ D, ‖A y-A x‖ ≤ ε) :
    |W.hessianDensity i B A D - W.mixedOperator i B (W.quadraticDCMap (A x)) D| ≤
      ((m+1:ℕ):ℝ)^2 * (ε*(W.traceMass i B).real D) := by
  rw [W.mixedOperator_quadratic]
  simp only [hessianDensity,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,← Finset.sum_sub_distrib]
  let e (a b : Fin (m+1)) := W.weightedCoefficient i B A a b D - component A a b x * W.coefficient i B a b D
  change |∑ a, ∑ b, e a b| ≤ _
  calc
    _ ≤ ∑ a, |∑ b, e a b| := Finset.abs_sum_le_sum_abs .. 
    _ ≤ ∑ a : Fin (m+1), ∑ b : Fin (m+1), |e a b| := Finset.sum_le_sum (fun a _ => Finset.abs_sum_le_sum_abs ..)
    _ ≤ ∑ _a : Fin (m+1), ∑ _b : Fin (m+1), ε*(W.traceMass i B).real D :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => W.coefficient_freeze i B h a b ms sub pos bound
    _ = _ := by simp [nsmul_eq_mul]; ring

private theorem estimate_hessian_near (f : W.dcSpace) (h : ContDiff ℝ 2 f.val) (x : Space (m+1))
    (hx : x ∈ interior W.region) (ε : ℝ) (pos : 0 < ε) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ EstimateOn (W.mixedOperator i B f - W.hessianDensity i B (actualHessian f.val))
      (W.traceMass i B) ((1+((m+1:ℕ):ℝ)^2)*ε) U := by
  let A : Space (m+1) → Bilinear (m+1) := actualHessian f.val
  let O := interior W.region ∩ A ⁻¹' ball (A x) ε
  have cont : Continuous A := actualHessian_continuous h
  have op : IsOpen O := isOpen_interior.inter (isOpen_ball.preimage cont)
  have mem : x ∈ O := ⟨hx,mem_ball_self pos⟩
  obtain ⟨r,rpos,inside⟩ := Metric.isOpen_iff.mp op x mem
  have half : 0 < r/2 := half_pos rpos
  let V : MixedChartWindow (m+1) :=
    ⟨ball x r,isOpen_ball,convex_ball _ _,closedBall x (r/2),isCompact_closedBall _ _,
      ⟨x,mem_closedBall_self half.le⟩,closedBall_subset_ball (by linarith)⟩
  have dom : V.domain ⊆ W.domain := fun _ hy => W.subset (interior_subset (inside hy).1)
  have reg : V.region ⊆ W.region := fun _ hy => interior_subset (inside (V.subset hy)).1
  have onV (y : Space (m+1)) (hy : y ∈ V.domain) : ‖A y-A x‖ ≤ ε := by
    have d : dist (A y) (A x) < ε := (inside hy).2
    rw [dist_eq_norm (A y) (A x)] at d
    exact d.le
  refine ⟨ball x (r/2),isOpen_ball,mem_ball_self half,?_⟩
  intro D ms incl
  have sub : D ⊆ interior V.region := incl.trans (interior_maximal ball_subset_closedBall isOpen_ball)
  have frozen := W.frozen_hessian_mass i B V dom reg f h (A x) ε onV ms sub
  have field := W.density_freeze i B (actualHessian_continuous h) x ms (incl.trans (ball_subset_closedBall.trans reg))
    pos.le (fun y hy => onV y (V.subset (interior_subset (sub hy))))
  rw [_root_.sub_apply]
  calc
    _ ≤ |W.mixedOperator i B f D-W.mixedOperator i B (W.quadraticDCMap (A x)) D| +
        |W.hessianDensity i B A D-W.mixedOperator i B (W.quadraticDCMap (A x)) D| := by
      simpa only [abs_sub_comm (W.mixedOperator i B (W.quadraticDCMap (A x)) D)] using
        abs_sub_le (W.mixedOperator i B f D) (W.mixedOperator i B (W.quadraticDCMap (A x)) D) (W.hessianDensity i B A D)
    _ ≤ _ := by
      change _ ≤ (1+((m+1:ℕ):ℝ)^2)*ε*(W.traceMass i B).real D
      nlinarith only [frozen,field]

/-- On each compact subset of the chart interior the first mixed operator on a
smooth test equals the tensor contraction with the continuous Hessian field. -/
theorem mixedOperator_eq_hessianDensity_on (f : W.dcSpace) (smooth : ContDiff ℝ 2 f.val)
    {K : Set (Space (m+1))} (hK : IsCompact K) (inside : K ⊆ interior W.region)
    {D : Set (Space (m+1))} (ms : MeasurableSet D) (sub : D ⊆ K) :
    W.mixedOperator i B f D = W.hessianDensity i B (actualHessian f.val) D := by
  let e := |W.mixedOperator i B f D - W.hessianDensity i B (actualHessian f.val) D|
  let c := (1+((m+1:ℕ):ℝ)^2)*(W.traceMass i B).real D
  have nonneg : 0 ≤ c := by dsimp [c]; positivity
  have bounds (ε : ℝ) (pos : 0 < ε) : e ≤ c*ε := by
    have est := estimateOn_of_compact_local hK (fun x hx => W.estimate_hessian_near i B f smooth x (inside hx) ε pos)
    simpa only [_root_.sub_apply,e,c,mul_right_comm] using est D ms sub
  by_contra neq
  have ep : 0 < e := abs_pos.mpr (sub_ne_zero.mpr neq)
  have cp : 0 < c+1 := by linarith only [nonneg]
  have test := bounds (e/(c+1)) (div_pos ep cp)
  rw [← mul_div_assoc,le_div_iff₀ cp] at test
  nlinarith only [test,ep]

end AFEquality.Extrusion.MixedChartWindow
