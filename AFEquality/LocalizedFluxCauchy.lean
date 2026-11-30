/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SmoothFluxEnergy

/-! The weighted column flux on a transition set is controlled by its trace mass
and the gradient energy there. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set MeasureTheory
variable {m : ℕ} (W : MixedChartWindow (m+1)) (i : Fin (m+2)) (B : Fin m → W.Entry)

theorem flux_pencil_column (u : Space (m+1) → ℝ) (f : Space (m+1) → ℝ) (b : Fin (m+1)) (t : ℝ) :
    ∀ᵐ x ∂W.traceMass i B, 0 ≤ W.fluxForm i B u u x+2*t*(f x*W.rowFlux i B u b x)
      +t^2*(f x^2*W.clippedDensity i B b b x) := by
  have h := (ae_all_iff.mpr fun a : Fin (m+1) => ae_all_iff.mpr fun b : Fin (m+1) => W.clippedDensity_eq i B a b)
  filter_upwards [h,W.densityForm_pos_ae i B] with x hx pos
  let v : Space (m+1) := WithLp.toLp 2 (fun a => axisDerivative u a x)
  let e : Space (m+1) := EuclideanSpace.single b (f x)
  have p := pos (v+t • e)
  rw [W.densityForm_pencil i B] at p
  have cross : W.densityForm i B x v e = f x*W.rowFlux i B u b x := by
    simp only [densityForm,rowFlux,hx,Finset.mul_sum,e,EuclideanSpace.single_apply]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_eq_single b]
    · simp [v]; ring
    · intro j _ hj; simp [hj,Ne.symm hj]
    · simp
  have diag : W.densityForm i B x e e = f x^2*W.clippedDensity i B b b x := by
    simp only [densityForm,e,EuclideanSpace.single_apply,hx]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single b]
      · simp [sq]
      · intro j _ hj; simp [hj,Ne.symm hj]
      · simp
    · intro a _ ha; simp [ha,Ne.symm ha]
    · simp
  rw [cross,diag] at p
  simpa only [densityForm,fluxForm,hx,v] using p

theorem compact_column_integrable {K : Set (Space (m+1))} (hc : IsCompact K)
    (f u : Space (m+1) → ℝ) (cf : Continuous f) (cu : ContDiff ℝ 1 u) (b : Fin (m+1)) :
    IntegrableOn (fun x => f x*W.rowFlux i B u b x) K (W.traceMass i B) := by
  simp only [rowFlux,Finset.mul_sum]
  apply integrable_finsetSum
  intro a _
  have cont := (cu.continuous_fderiv (by decide)).clm_apply (continuous_const (y:=coordinateAxis a))
  simpa only [IntegrableOn,Pi.mul_apply,axisDerivative,mul_assoc] using W.compact_mul_integrable i B hc (cf.mul cont) (W.clippedDensity_bounded i B a b)

theorem column_transition_bound (u f θ : Space (m+1) → ℝ) (cu : ContDiff ℝ 1 u)
    (cf : Continuous f) (cθ : Continuous θ) (nonneg : ∀ x, 0≤θ x)
    (K : Set (Space (m+1))) (hc : IsCompact K) (b : Fin (m+1))
    (S : Set (Space (m+1))) (ms : MeasurableSet S) (inside : S ⊆ K) (one : ∀ x ∈ S, θ x=1)
    (F : ℝ) (bound : ∀ x ∈ S, |f x| ≤ F) (Fpos : 0 ≤ F) :
    (∫ x in S, f x*W.rowFlux i B u b x ∂W.traceMass i B)^2 ≤
      (∫ x in K, θ x*W.fluxForm i B u u x ∂W.traceMass i B) * (F^2*(W.traceMass i B).real S) := by
  let τ := W.traceMass i B
  let q := W.fluxForm i B u u
  let j := fun x => f x*W.rowFlux i B u b x
  let d := fun x => f x^2*W.clippedDensity i B b b x
  have qiK : IntegrableOn q K τ := by
    simpa using W.compact_flux_integrable i B hc (fun _ => 1) u u continuous_const cu cu
  have ji : IntegrableOn j S τ := (W.compact_column_integrable i B hc f u cf cu b).mono_set inside
  have di : IntegrableOn d S τ := (W.compact_mul_integrable i B hc (cf.pow 2) (W.clippedDensity_bounded i B b b)).mono_set inside
  have qpos := W.fluxForm_nonnegative i B u
  have dp : 0 ≤ᵐ[τ.restrict S] d := by
    apply ae_restrict_of_ae
    filter_upwards [W.clippedDensity_eq i B b b,W.densityForm_pos_ae i B] with x eq ps
    have ee := ps (EuclideanSpace.single b 1)
    simp [densityForm,EuclideanSpace.single_apply] at ee
    exact mul_nonneg (sq_nonneg _) (eq.symm ▸ ee)
  have cs := flux_energy_cauchy_schwarz (τ.restrict S) q j d (qiK.mono_set inside) ji di dp
    (fun t => ae_restrict_of_ae (W.flux_pencil_column i B u f b t))
  have qθ : (∫ x in S, q x ∂τ) ≤ ∫ x in K, θ x*q x ∂τ := by
    calc
      _ = ∫ x in S, θ x*q x ∂τ := setIntegral_congr_fun ms fun x hx => by rw [one x hx,one_mul]
      _ ≤ _ := setIntegral_mono_set (W.compact_flux_integrable i B hc θ u u cθ cu cu)
        (ae_restrict_of_ae (qpos.mono fun x hp => mul_nonneg (nonneg x) hp)) (Filter.Eventually.of_forall inside)
  have dF : (∫ x in S, d x ∂τ) ≤ F^2*τ.real S := by
    calc
      _ ≤ ∫ _ in S, F^2 ∂τ := by
        apply integral_mono_ae di (integrable_const _)
        filter_upwards [ae_restrict_mem ms] with x hx
        have a := (W.clippedDensity_bounded i B b b).2
        have hi : W.clippedDensity i B b b x ≤ 1 := max_le (by norm_num) (min_le_right _ _)
        exact (mul_le_of_le_one_right (sq_nonneg _) hi).trans (sq_le_sq' (abs_le.mp (bound x hx)).1 (abs_le.mp (bound x hx)).2)
      _ = _ := by simp [mul_comm]
  exact cs.trans (mul_le_mul qθ dF (integral_nonneg_of_ae dp)
    (integral_nonneg_of_ae (ae_restrict_of_ae (qpos.mono fun x h => mul_nonneg (nonneg x) h))))

end AFEquality.Extrusion.MixedChartWindow
