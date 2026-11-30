/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CompactWallStress
import AFEquality.WallEdgeTensor

/-! Two independent normal fluxes control every component of the cut planar
stress. In particular a quadratic mass bound makes a corner removable. -/

noncomputable section
namespace AFEquality.WallStress
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
open Extrusion.MixedChartWindow

variable (W : Extrusion.MixedChartWindow 2) (i : Fin 3) (B : Fin 1 → W.Entry)
    (v : Fin 2 → Space 2) (ind : LinearIndependent ℝ v)

include ind

/-- A uniform bound on signed variation by the two positive diagonal
contractions. The independent normals need not be orthogonal. -/
theorem variation_le_frame (x y : Space 2) :
    ∃ C : ℝ≥0, (W.mixedHessianTensor i B x y).variation ≤
      C • (∑ a, W.mass i (Fin.cons (W.rankOneQuadratic (v a)) B)) := by
  classical
  let basis := basisOfLinearIndependentOfCardEqFinrank ind (by simp)
  have vb : (basis : Fin 2 → Space 2) = v := coe_basisOfLinearIndependentOfCardEqFinrank ..
  let k (a b : Fin 2) := basis.repr x a * basis.repr y b
  let μ (a : Fin 2) := W.mass i (Fin.cons (W.rankOneQuadratic (v a)) B)
  let σ := ∑ a, μ a
  let T := W.mixedHessianTensor i B
  have repr (z : Space 2) : ∑ a, basis.repr z a • v a = z := by
    simpa only [← vb] using basis.sum_repr z
  have expand : T x y = ∑ a, ∑ b, (k a b) • T (v a) (v b) := by
    calc T x y = T (∑ a, basis.repr x a • v a) (∑ b, basis.repr y b • v b) := by rw [repr,repr]
         _ = _ := by
           simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.smul_sum,smul_smul,k]
           rw [Finset.sum_comm]
           simp only [mul_comm]
  let C : ℝ≥0 := ∑ a, ∑ b, ‖k a b‖₊
  change ∃ C : ℝ≥0, (T x y).variation ≤ C • σ
  refine ⟨C,VectorMeasure.variation_le_of_forall_enorm_le fun D ms => ?_⟩
  have mass (a : Fin 2) : T (v a) (v a) D ≤ σ.real D := by
    have m : μ a ≤ σ := Finset.single_le_sum (f:=μ) (fun j _ => Measure.zero_le (μ j)) (Finset.mem_univ a)
    rw [show T (v a) (v a) = (μ a).toSignedMeasure from W.mixedHessianTensor_diagonal i B _,
      Measure.toSignedMeasure_apply_measurable ms]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (m D)
  have term (a b : Fin 2) : |T (v a) (v b) D| ≤ σ.real D := by
    have h := W.mixedHessianTensor_abs_le i B (v a) (v b) ms
    change |T (v a) (v b) D| ≤ (T (v a) (v a) D + T (v b) (v b) D) / 2 at h
    linarith only [h,mass a,mass b]
  have ab : |T x y D| ≤ (C:ℝ)*σ.real D := by
    rw [expand]
    simp only [sum_apply,_root_.smul_apply,smul_eq_mul]
    calc |∑ a, ∑ b, k a b * T (v a) (v b) D|
        ≤ ∑ a, |∑ b, k a b * T (v a) (v b) D| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, ∑ b, |k a b * T (v a) (v b) D| :=
        Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, ∑ b, |k a b| * σ.real D := by
        apply Finset.sum_le_sum; intro a _
        apply Finset.sum_le_sum; intro b _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (term a b) (abs_nonneg _)
      _ = _ := by simp [C,← Finset.sum_mul,Real.norm_eq_abs]
  apply (ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top _ _)).mp
  simpa [Measure.smul_apply,ENNReal.toReal_mul,Measure.real,Real.norm_eq_abs] using ab

/-- Bounds on the two ambient normal stresses in shrinking balls imply
the vanishing density needed by the puncture-removal theorem. -/
theorem corner_density_of_frame (c : Space 2) {K : Set (Space 2)} (ms : MeasurableSet K)
    (small : ∀ a, Tendsto (fun r : ℝ =>
      ((W.mass i (Fin.cons (W.rankOneQuadratic (v a)) B)).restrict K).real (ball c r)/r)
      (𝓝[>] 0) (𝓝 0)) (x y : Space 2) :
    Tendsto (fun r : ℝ => ((W.mixedHessianTensor i B x y).restrict K).variation.real (ball c r)/r)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,frame⟩ := variation_le_frame W i B v ind x y
  let μ (a : Fin 2) := W.mass i (Fin.cons (W.rankOneQuadratic (v a)) B)
  have lim : Tendsto (fun r : ℝ => (C:ℝ)*∑ a, (μ a |>.restrict K).real (ball c r)/r)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ (fun a _ => small a))
  apply squeeze_zero' _ _ lim
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_nonneg ENNReal.toReal_nonneg (show 0<r from hr).le
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have pos : 0 ≤ r := (show 0<r from hr).le
    have h := ENNReal.toReal_mono (measure_ne_top _ _) (frame (ball c r ∩ K))
    rw [VectorMeasure.variation_restrict ms,measureReal_restrict_apply isOpen_ball.measurableSet]
    simp only [measureReal_restrict_apply isOpen_ball.measurableSet,← Finset.sum_div,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ pos
    change (W.mixedHessianTensor i B x y).variation.real (ball c r ∩ K) ≤
      (C • ∑ a, μ a).real (ball c r ∩ K) at h
    rw [measureReal_nnreal_smul_apply,Fin.sum_univ_two,measureReal_add_apply] at h
    simpa only [Fin.sum_univ_two] using h

end AFEquality.WallStress
