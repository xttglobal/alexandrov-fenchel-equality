/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The boundary layer estimate in terms of the three scalar
densities η²Tₜₜ, η T(eₜ,∇η), and T(∇η,∇η) with respect to a control measure. -/

noncomputable section
namespace AFEquality.WallEdge
open Set Filter MeasureTheory
open scoped Topology ContDiff

/-- A smooth version of the negative ramp. Its derivative is identically
one on the *closed* target layer, so atoms on the upper boundary are included. -/
private theorem smoothRamp {r s : ℝ} (hrs : r < s) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 ≤ deriv φ t ∧ deriv φ t ≤ 1) ∧
      (∀ t ≤ r, deriv φ t = 1) ∧ (∀ t, s ≤ t → φ t = 0 ∧ deriv φ t = 0) ∧
      ∀ t, 0 ≤ t → |φ t| ≤ s * deriv φ t := by
  let ψ (t : ℝ) := Real.smoothTransition ((s-t)/(s-r))
  have sm : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const _)
  have anti : Antitone ψ := fun x y h => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr hrs.le))
  have off (t : ℝ) (ht : s ≤ t) : ψ t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht)
      (sub_nonneg.mpr hrs.le))
  let φ (t : ℝ) := ∫ u in s..t, ψ u
  have d (t : ℝ) : HasDerivAt φ (ψ t) t := intervalIntegral.integral_hasDerivAt_right
    (sm.continuous.intervalIntegrable _ _) sm.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    sm.continuous.continuousAt
  have de : deriv φ = ψ := funext fun t => (d t).deriv
  refine ⟨φ,contDiff_infty_iff_deriv.mpr ⟨fun t => (d t).differentiableAt,de ▸ sm⟩,?_⟩
  rw [de]
  refine ⟨fun t => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,
    fun t ht => Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hrs)).mpr (by linarith)), ?_, ?_⟩
  · intro t ht
    refine ⟨?_,off t ht⟩
    change (∫ u in s..t, ψ u) = 0
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_eq_zero_of_forall_eq_zero fun u hu => off u hu.1.le
  · intro t ht
    by_cases h : t ≤ s
    · change |∫ u in s..t, ψ u| ≤ _
      rw [intervalIntegral.integral_symm,abs_neg,abs_of_nonneg
        (intervalIntegral.integral_nonneg_of_forall h fun _ => Real.smoothTransition.nonneg _)]
      have bound := intervalIntegral.integral_mono_on (μ := volume) h
        (sm.continuous.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        (fun x (hx : x ∈ Icc t s) => anti hx.1)
      rw [intervalIntegral.integral_const,smul_eq_mul] at bound
      exact bound.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.smoothTransition.nonneg _))
    · have st : s ≤ t := le_of_not_ge h
      have z : φ t = 0 := by
        change (∫ u in s..t, ψ u) = 0
        rw [intervalIntegral.integral_of_le st]
        exact setIntegral_eq_zero_of_forall_eq_zero fun u hu => off u hu.1.le
      simp [z,off t st]

/-- Completing the square in the PSD normal/gradient block, including the
case where the ramp derivative vanishes. -/
private theorem layer_pointwise {N M Y s d v : ℝ} (hY : 0 ≤ Y)
    (psd : ∀ a b : ℝ, 0 ≤ a^2*N + 2*a*b*M + b^2*Y)
    (hs : 0 ≤ s) (hd : 0 ≤ d) (hd' : d ≤ 1) (hv : |v| ≤ s*d) :
    d*N ≤ 2*(d*N+2*v*M)+4*s^2*Y := by
  rcases hd.eq_or_lt with hd | hd
  · subst d
    have z := abs_nonpos_iff.mp (by simpa using hv : |v| ≤ 0)
    subst v
    nlinarith [mul_nonneg (sq_nonneg s) hY]
  · have p := psd d (2*v)
    have vsq : v^2 ≤ (s*d)^2 := (sq_le_sq.mpr (by rwa [abs_of_nonneg (mul_nonneg hs hd.le)]))
    have dsq : d^2 ≤ d := by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd')]
    have vs : v^2 ≤ s^2*d := by nlinarith [mul_le_mul_of_nonneg_left dsq (sq_nonneg s)]
    have diff := mul_nonneg (sub_nonneg.mpr vs) hY
    apply (mul_le_mul_iff_of_pos_left hd).mp
    nlinarith only [p,diff]

/-- The sharp closed-layer estimate for a PSD stress in its Radon–Nikodým
coordinates. The weak equation is the normal test with field η²φ(t)eₜ. -/
theorem normal_layer_of_weak_tests {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (t N M Y : X → ℝ) (ht : Measurable t)
    (half : ∀ᵐ x ∂μ, 0 ≤ t x) (nInt : Integrable N μ) (mInt : Integrable M μ)
    (yInt : Integrable Y μ)
    (pos : ∀ᵐ x ∂μ, 0 ≤ N x ∧ 0 ≤ Y x ∧
      ∀ a b : ℝ, 0 ≤ a^2*N x + 2*a*b*M x + b^2*Y x)
    (weak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ →
      (∫ x, deriv φ (t x)*N x + 2*φ (t x)*M x ∂μ) = 0)
    {r : ℝ} (hr : 0 < r) :
    (∫ x in {x | t x ≤ r}, N x ∂μ) ≤ 4*r^2*(∫ x in {x | t x ≤ r}, Y x ∂μ) := by
  classical
  let A (s : ℝ) := {x | t x ≤ s}
  have ms (s) : MeasurableSet (A s) := measurableSet_le ht measurable_const
  have at_s (s : ℝ) (hrs : r < s) :
      (∫ x in A r, N x ∂μ) ≤ 4*s^2*(∫ x in A s, Y x ∂μ) := by
    obtain ⟨φ,smooth,bnd,one,off,ramp⟩ := smoothRamp hrs
    let F (x : X) := deriv φ (t x)*N x + 2*φ (t x)*M x
    have iF : Integrable F μ := by
      apply Integrable.add
      · apply nInt.bdd_mul ((smooth.continuous_deriv (by decide)).measurable.comp ht).aestronglyMeasurable
        exact ae_of_all _ fun x => (abs_of_nonneg (bnd _).1).symm ▸ (bnd _).2
      · apply mInt.bdd_mul (c := 2*s) ((measurable_const.mul (smooth.continuous.measurable.comp ht)).aestronglyMeasurable)
        filter_upwards [half] with x hx
        change |2*φ (t x)| ≤ 2*s
        rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        exact mul_le_mul_of_nonneg_left ((ramp _ hx).trans
          (mul_le_of_le_one_right (hr.trans hrs).le (bnd _).2)) (by norm_num)
    have test : ∫ x, F x ∂μ = 0 := weak φ smooth
    have bound : ∀ᵐ x ∂μ, (A r).indicator N x ≤
        2*F x + (4*s^2)*(A s).indicator Y x := by
      filter_upwards [half,pos] with x hx hp
      by_cases hs : x ∈ A s
      · rw [indicator_of_mem hs]
        have le := layer_pointwise hp.2.1 hp.2.2 (hr.trans hrs).le
          (bnd (t x)).1 (bnd (t x)).2 (ramp _ hx)
        refine le_trans ?_ le
        by_cases h : x ∈ A r
        · rw [indicator_of_mem h,one _ h,one_mul]
        · rw [indicator_of_notMem h]
          exact mul_nonneg (bnd _).1 hp.1
      · have h : x ∉ A r := fun h => hs (le_trans h hrs.le)
        obtain ⟨z,dz⟩ := off (t x) (le_of_not_ge hs)
        simp [indicator_of_notMem h,indicator_of_notMem hs,F,z,dz]
    have sum := integral_mono_ae (nInt.indicator (ms r))
      ((iF.const_mul 2).add ((yInt.indicator (ms s)).const_mul (4*s^2))) bound
    simp only [Pi.add_apply] at sum
    rwa [integral_indicator (ms r),integral_add (iF.const_mul 2)
      ((yInt.indicator (ms s)).const_mul _),integral_const_mul,integral_const_mul,
      test,mul_zero,zero_add,integral_indicator (ms s)] at sum
  obtain ⟨s,anti,above,lim⟩ := exists_seq_strictAnti_tendsto r
  have sets : Antitone (fun j => A (s j)) := fun i j hij _ hx => le_trans hx (anti.antitone hij)
  have inter : (⋂ j, A (s j)) = A r := by
    ext x
    exact mem_iInter.trans ⟨fun h => ge_of_tendsto lim (Eventually.of_forall h),
      fun h j => le_trans h (above j).le⟩
  have intlim := tendsto_setIntegral_of_antitone (μ := μ) (fun j => ms (s j)) sets
    ⟨0,yInt.integrableOn⟩
  rw [inter] at intlim
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (((lim.pow 2).const_mul 4).mul intlim)
    (Eventually.of_forall fun j => at_s (s j) (above j))

end AFEquality.WallEdge
