/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.HessianDensityWeights
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-! Bounds for the mixed coefficients with one collapsing diagonal entry.
The estimates are uniform in the measurable slope cut. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
variable {m : ℕ} (W : MixedChartWindow (m+1)) (i : Fin (m+2))

/-- Scale the positive tensor before taking its variation. This retains
the individual diagonal measures in the bound for every measurable cut. -/
theorem mixed_coefficient_variation_scaled (B : Fin m → W.Entry) (a b : Fin (m+1))
    (t : ℝ≥0) (ht : 0<t) :
    (W.coefficient i B a b).variation ≤ t • W.mass i (Fin.cons (W.rankOneQuadratic (coordinateAxis a)) B) +
      t⁻¹ • W.mass i (Fin.cons (W.rankOneQuadratic (coordinateAxis b)) B) := by
  apply VectorMeasure.variation_le_of_forall_enorm_le
  intro D hD
  let u := coordinateAxis a
  let v := coordinateAxis b
  have ht' : 0 < (t:ℝ) := ht
  have bound := W.mixedHessianTensor_abs_le i B ((t:ℝ) • u) v hD
  simp only [map_smul,LinearMap.smul_apply,_root_.smul_apply,smul_eq_mul,abs_mul,abs_of_pos ht'] at bound
  apply (ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top _ _)).mp
  rw [← Measure.real,measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
    measureReal_nnreal_smul_apply,measureReal_nnreal_smul_apply,NNReal.coe_inv]
  have diag (w : Space (m+1)) : (W.mass i (Fin.cons (W.rankOneQuadratic w) B)).real D =
      W.mixedHessianTensor i B w w D := by
    rw [W.mixedHessianTensor_diagonal,Measure.toSignedMeasure_apply_measurable hD]
  rw [diag,diag]
  change ‖W.mixedHessianTensor i B u v D‖ₑ.toReal ≤ _
  simp only [toReal_enorm,Real.norm_eq_abs]
  apply (mul_le_mul_iff_of_pos_left ht').mp
  rw [mul_add,← mul_assoc (t:ℝ) (t:ℝ)⁻¹, mul_inv_cancel₀ ht'.ne',one_mul]
  nlinarith only [bound,abs_nonneg (W.mixedHessianTensor i B u v D),W.mixedHessianTensor_pos i B v hD,
    mul_nonneg (mul_self_nonneg (t:ℝ)) (W.mixedHessianTensor_pos i B u hD)]

/-- If axial mass vanishes in the limit on a compact window and a
transverse mass stays bounded there, every bounded test of the mixed
coefficient tends to zero, uniformly over measurable subsets of the window. -/
theorem tendsto_cut_coefficient_of_diagonal (B : ℕ → Fin m → W.Entry) (a b : Fin (m+1))
    (K : Set (Space (m+1))) (E : ℕ → Set (Space (m+1))) (sub : ∀ k, E k ⊆ K)
    (vanish : Tendsto (fun k => (W.mass i (Fin.cons (W.rankOneQuadratic (coordinateAxis a)) (B k))).real K)
      atTop (𝓝 0)) {A M : ℝ} (hA : 0≤A) (hM : 0≤M)
    (bounded : ∀ k, (W.mass i (Fin.cons (W.rankOneQuadratic (coordinateAxis b)) (B k))).real K ≤ A)
    (g : ℕ → Space (m+1) → ℝ) (test : ∀ k x, x∈E k → ‖g k x‖ ≤ M) :
    Tendsto (fun k => ∫ᵛ x in E k, g k x ∂•(W.coefficient i (B k) a b)) atTop (𝓝 0) := by
  let μ (k : ℕ) (d : Fin (m+1)) := W.mass i (Fin.cons (W.rankOneQuadratic (coordinateAxis d)) (B k))
  have est (k : ℕ) (t : ℝ≥0) (ht : 0<t) :
      |∫ᵛ x in E k, g k x ∂•(W.coefficient i (B k) a b)| ≤ M*((t:ℝ)*(μ k a).real K + (t:ℝ)⁻¹*A) := by
    have hv := W.mixed_coefficient_variation_scaled i (B k) a b t ht
    have bnd := VectorMeasure.norm_setIntegral_le_of_norm_le_const
      (B := ContinuousLinearMap.lsmul ℝ ℝ) (μ := W.coefficient i (B k) a b) (test k)
    rw [ContinuousLinearMap.opNorm_lsmul, mul_one,Real.norm_eq_abs] at bnd
    apply bnd.trans (mul_le_mul_of_nonneg_left _ hM)
    have meas := (hv (E k)).trans (measure_mono (μ := t • μ k a+t⁻¹ • μ k b) (sub k))
    have real := (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr meas
    change _ ≤ (t • μ k a+t⁻¹ • μ k b).real K at real
    rw [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),measureReal_nnreal_smul_apply,
      measureReal_nnreal_smul_apply,NNReal.coe_inv] at real
    have hbk : (μ k b).real K ≤ A := bounded k
    exact real.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbk (inv_nonneg.mpr t.coe_nonneg)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let r := (2*M*A+1)/ε
  have hr : 0<r := by dsimp [r]; positivity
  let t : ℝ≥0 := ⟨r,hr.le⟩
  have small : M*(r⁻¹*A)<ε/2 := by
    rw [show M*(r⁻¹*A)=(M*A)/r by ring,div_lt_iff₀ hr]
    dsimp [r]
    field_simp
    nlinarith
  have lim : Tendsto (fun k => M*(r*(μ k a).real K)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=M)).mul ((tendsto_const_nhds (x:=r)).mul vanish)
  filter_upwards [lim.eventually_lt_const (half_pos hε)] with k hk
  rw [Real.dist_eq,sub_zero]
  have e := est k t hr
  change _ ≤ M*(r*(μ k a).real K + r⁻¹*A) at e
  linarith only [e,small,hk,mul_add M (r*(μ k a).real K) (r⁻¹*A)]

end AFEquality.Extrusion.MixedChartWindow
