/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SmoothFluxEnergy

/-! A uniform bound on the energy of the plateau cutoffs of smooth convex gap approximants. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set MeasureTheory
variable {m : ℕ} (W : MixedChartWindow (m+1)) (i : Fin (m+2)) (B : Fin m → W.Entry)

theorem traceOperator_zero_off {θ : Space (m+1) → ℝ} {x : Space (m+1)} (hx : x ∉ tsupport θ) :
    W.traceOperator i B (actualHessian θ) x=0 := by
  have out : x ∉ tsupport (fderiv ℝ θ) := fun h => hx (tsupport_fderiv_subset ℝ h)
  have z : actualHessian θ x=0 := fderiv_of_notMem_tsupport ℝ out
  by_cases mem : x∈W.region <;> simp [traceOperator,boundedComponent,mem,component,z]

theorem uniform_plateau_energy (θ : Space (m+1) → ℝ) (cθ : ContDiff ℝ 2 θ) (loc : W.Localized θ)
    (nn : ∀ x, 0≤θ x) :
    ∃ C : ℝ, 0≤C ∧ ∀ (δ : ℝ) (_ : 0<δ) (g h : W.Entry) (_ : ContDiff ℝ 2 g.val) (_ : ContDiff ℝ 2 h.val),
      (∀ x ∈ tsupport θ, -δ ≤ g.val x-h.val x) →
      (∫ x, θ x*W.traceOperator i B (actualHessian g.val) x ∂W.traceMass i B) ≤ δ →
      let w := fun x => g.val x-h.val x
      let U := fun x => fluxPlateau (w x / δ)
      (∫ x in tsupport θ, θ x*W.fluxForm i B U U x ∂W.traceMass i B) ≤ C := by
  let τ := W.traceMass i B
  let K := tsupport θ
  let L := W.traceOperator i B (actualHessian θ)
  let A := ∫ x, |L x| ∂τ
  obtain ⟨M,mp,md⟩ := deriv_fluxPlateau_bounded
  have pp : 0<Real.exp (-1) := Real.exp_pos _
  have ep : 0<Real.exp 1 := Real.exp_pos _
  have ap : 0≤A := integral_nonneg fun x => abs_nonneg _
  refine ⟨M^2*((Real.exp 1*A+Real.exp 1)/Real.exp (-1)),by positivity,?_⟩
  intro δ dp g h cg ch lower small
  let w := fun x => g.val x-h.val x
  let U := fun x => fluxPlateau (w x/δ)
  let q := W.fluxForm i B w w
  let T := {x | w x ≤ δ}
  have cw : ContDiff ℝ 2 w := cg.sub ch
  have cU : ContDiff ℝ 1 U := (fluxPlateau_smooth.of_le (by decide)).comp ((cw.of_le (by decide)).div_const _)
  have tm : MeasurableSet T := measurableSet_le cw.continuous.measurable measurable_const
  have lb := W.traceOperator_bounded i B (actualHessian_continuous cθ)
  have pL : Integrable (fun x => fluxWeight δ (w x)*L x) τ := by
    have hI := W.compact_mul_integrable i B loc.1 ((fluxWeight_smooth δ).continuous.comp cw.continuous) lb
    apply (integrable_indicator_iff loc.1.measurableSet).mpr hI |>.congr
    filter_upwards with x
    by_cases mem : x∈K
    · exact indicator_of_mem mem _
    · have z : L x=0 := W.traceOperator_zero_off i B mem
      rw [indicator_of_notMem mem,z,mul_zero]
  have weighted : (∫ x, fluxWeight δ (w x)*L x ∂τ) ≤ Real.exp 1*A := by
    rw [show Real.exp 1*A=∫ x, Real.exp 1*|L x| ∂τ from (integral_const_mul ..).symm]
    apply integral_mono_ae pL ((lb.integrable τ).abs.const_mul _)
    filter_upwards with x
    by_cases mK : x∈K
    · exact (mul_le_mul_of_nonneg_left (le_abs_self _) (fluxWeight_pos ..).le).trans
        (mul_le_mul_of_nonneg_right (fluxWeight_upper dp (lower x mK)) (abs_nonneg _))
    · have z : L x=0 := W.traceOperator_zero_off i B mK
      rw [z,mul_zero]; positivity
  let E := ∫ x in T, θ x*q x ∂τ.restrict K
  have estimate := W.fluxWeight_layer_bound i B dp g h cg ch θ cθ loc nn (fun x nz => lower x (subset_tsupport _ nz))
  change Real.exp (-1)*E ≤ δ^2*(∫ x, fluxWeight δ (w x)*L x ∂τ) + δ*Real.exp 1*_ at estimate
  have scaled : E ≤ δ^2*((Real.exp 1*A+Real.exp 1)/Real.exp (-1)) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ pp).mpr
    calc
        E*Real.exp (-1) ≤ _ := by simpa [mul_comm E] using estimate
        _ ≤ δ^2*(Real.exp 1*A)+(δ*Real.exp 1)*δ := add_le_add (mul_le_mul_of_nonneg_left weighted (sq_nonneg _)) (mul_le_mul_of_nonneg_left small (by positivity))
        _ = δ^2*(Real.exp 1*A+Real.exp 1) := by ring
  have qi := W.compact_flux_integrable i B loc.1 θ w w cθ.continuous (cw.of_le (by decide)) (cw.of_le (by decide))
  have ui := W.compact_flux_integrable i B loc.1 θ U U cθ.continuous cU cU
  have pu : (∫ x in K, θ x*W.fluxForm i B U U x ∂τ) ≤ (M^2/δ^2)*E := by
    rw [show E=∫ x, T.indicator (fun y => θ y*q y) x ∂τ.restrict K from (integral_indicator tm).symm,← integral_const_mul]
    apply integral_mono_ae ui ((qi.indicator tm).const_mul _)
    filter_upwards [ae_restrict_of_ae (W.fluxForm_nonnegative i B w)] with x qpos
    rw [W.fluxForm_plateau i B w (cw.of_le (by decide))]
    by_cases mem : x∈T
    · rw [indicator_of_mem mem]
      have scalar := div_le_div_of_nonneg_right (sq_le_sq' (abs_le.mp (md (w x/δ))).1 (abs_le.mp (md _)).2) (sq_nonneg δ)
      rw [div_pow]
      nlinarith only [mul_le_mul_of_nonneg_right scalar (mul_nonneg (nn x) qpos)]
    · rw [indicator_of_notMem mem,deriv_fluxPlateau_zero (fun hm => mem ((div_le_one dp).mp hm.2))]
      simp
  calc
    _ ≤ _ := pu
    _ ≤ _ := mul_le_mul_of_nonneg_left scaled (by positivity : 0≤M^2/δ^2)
    _ = _ := by field_simp

end AFEquality.Extrusion.MixedChartWindow
