/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MinkowskiExistence
import AFEquality.IntrinsicAnnihilator

/-! Intrinsic rigidity from tests by all bounded-density diagonal areas. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory Filter
open scoped NNReal RealInnerProductSpace
variable {n m : ℕ}

private theorem tilt_moment (μ : Measure (Sphere n)) [IsFiniteMeasure μ]
    (center : centeredSpherical μ) (span : spanningSpherical μ) (g : C(Sphere n,ℝ))
    (zero : weightedMoment μ g = 0) :
    ∃ (a : ℝ) (ν : Measure (Sphere n)), 0 < a ∧ IsFiniteMeasure ν ∧
      centeredSpherical ν ∧ spanningSpherical ν ∧ ν ≤ (2:ℝ≥0) • μ ∧
      ∀ p : C(Sphere n,ℝ), (∫ u, p u ∂ν) = (∫ u, p u ∂μ) + a * ∫ u, g u * p u ∂μ := by
  let a := (‖g‖+1)⁻¹
  have ap : 0 < a := inv_pos.mpr (by positivity)
  have bound : a * ‖g‖ < 1 := by
    have e : a * (‖g‖+1) = 1 := inv_mul_cancel₀ (by positivity)
    nlinarith only [e,ap]
  let w := fun u => 1 + a * g u
  have bounds (u) : 0 < w u ∧ w u ≤ 2 := by
    have b : |a*g u| < 1 := by
      rw [abs_mul,abs_of_pos ap]
      exact (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm u) ap.le).trans_lt bound
    obtain ⟨lo,hi⟩ := abs_lt.mp b
    dsimp [w]
    constructor <;> linarith
  let ρ := fun u => ENNReal.ofReal (w u)
  let ν := μ.withDensity ρ
  have meas : Measurable ρ := ENNReal.continuous_ofReal.measurable.comp
    ((continuous_const.add (continuous_const.mul g.continuous)).measurable)
  have up : ν ≤ (2:ℝ≥0) • μ := by
    have le : ρ ≤ᵐ[μ] fun _ => (2:ENNReal) := Eventually.of_forall fun u => by
      exact (ENNReal.ofReal_le_ofReal (bounds u).2).trans_eq (by norm_num)
    have b : ν ≤ (2:ENNReal) • μ := by
      simpa only [ν,withDensity_const] using (withDensity_mono (μ:=μ) le)
    change ν ≤ (((2:ℝ≥0) : ENNReal)) • μ
    simpa using b
  have ac : μ ≪ ν := withDensity_absolutelyContinuous' meas.aemeasurable
    (Eventually.of_forall fun u => (ENNReal.ofReal_pos.mpr (bounds u).1).ne')
  have sp : spanningSpherical ν := by
    apply top_unique
    rw [← span]
    exact Submodule.span_mono (image_mono ac.support_mono)
  have tests (p : C(Sphere n,ℝ)) : (∫ u, p u ∂ν) = (∫ u, p u ∂μ) + a * ∫ u, g u * p u ∂μ := by
    change (∫ u, p u ∂μ.withDensity ρ) = _
    rw [integral_withDensity_eq_integral_toReal_smul meas (Eventually.of_forall fun u => ENNReal.ofReal_lt_top) p]
    have id (u) : (ρ u).toReal • p u = p u + a*(g u*p u) := by
      rw [show (ρ u).toReal = w u from ENNReal.toReal_ofReal (bounds u).1.le]
      dsimp [w,smul_eq_mul]; ring
    have i1 := p.continuous.integrable_of_hasCompactSupport (μ:=μ) (HasCompactSupport.of_compactSpace _)
    have i2 : Integrable (fun u => g u * p u) μ :=
      (g.continuous.mul p.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp_rw [id]
    rw [integral_add i1 (i2.const_mul a),integral_const_mul]
  refine ⟨a,ν,ap,isFiniteMeasure_of_le ((2:ℝ≥0) • μ) up,?_,sp,up,tests⟩
  intro x
  let p : C(Sphere n,ℝ) := ⟨fun u => ⟪u.val,x⟫,continuous_subtype_val.inner continuous_const⟩
  have tx := tests p
  have point : (∫ u, g u*p u ∂μ) = 0 := by
    have eq := (innerSL ℝ x).integral_comp_comm (weightedMoment_integrable μ g)
    rw [show (∫ u : Sphere n, g u • u.val ∂μ) = 0 from zero,map_zero] at eq
    simp only [map_smul,smul_eq_mul,innerSL_apply_apply] at eq
    simpa only [p,ContinuousMap.coe_mk,real_inner_comm x] using eq
  rw [point,show (∫ u, p u ∂μ) = 0 from center x,mul_zero,add_zero] at tx
  exact tx

/-- These tests suffice for linearity on the support. Every test is the area of a
full-dimensional body and is bounded by twice the original measure. -/
theorem linear_on_support_of_dominated_diagonal (μ : Measure (Sphere (m+2))) [IsFiniteMeasure μ]
    (center : centeredSpherical μ) (span : spanningSpherical μ) (f : C(Sphere (m+2),ℝ))
    (tests : ∀ Q : Body (m+2), (0 : Space (m+2)) ∈ interior (Q : Set _) →
      (mixedAreaMeasure (fun _ : Fin (m+1) => Q) : Measure _) ≤ (2:ℝ≥0) • μ →
      (∫ u, f u ∂(mixedAreaMeasure (fun _ : Fin (m+1) => Q))) = 0) :
    ∃ v : Space (m+2), ∀ u ∈ μ.support, f u = ⟪u.val,v⟫ := by
  apply linear_on_support_of_zero_moments
  intro g zero
  have test (ν : Measure (Sphere (m+2))) [IsFiniteMeasure ν] (hn : centeredSpherical ν)
      (sp : spanningSpherical ν) (b : ν ≤ (2:ℝ≥0) • μ) : (∫ u, f u ∂ν) = 0 := by
    obtain ⟨Q,hi,eq⟩ := minkowski_existence ν hn sp
    exact eq ▸ tests Q hi (eq ▸ b)
  have baseline := test μ center span (by
    rw [show (2:ℝ≥0) = 1+1 by norm_num,add_smul,one_smul]
    exact Measure.le_add_left le_rfl)
  obtain ⟨a,ν,ap,finite,cen,sp,up,eq⟩ := tilt_moment μ center span g zero
  letI := finite
  have h := eq f
  rw [test ν cen sp up,baseline,zero_add,eq_comm,mul_eq_zero] at h
  simpa [mul_comm] using h.resolve_left ap.ne'

end AFEquality
