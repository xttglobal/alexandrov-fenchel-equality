/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WeakContinuity

/-! The compactness estimate for finite-dimensional spaces of traces. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory Filter
open scoped Topology
variable {n : ℕ}

private theorem continuous_joint_sphere_integral :
    Continuous (fun p : FiniteMeasure (Sphere n) × C(Sphere n, ℝ) => ∫ u, p.2 u ∂p.1) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨μ,g⟩
  let T := FiniteMeasure (Sphere n) × C(Sphere n,ℝ)
  let err (p : T) := (∫ u, p.2 u ∂p.1) - ∫ u, g u ∂p.1
  have bound (p : T) : ‖err p‖ ≤ ‖p.2-g‖ * (p.1.mass : ℝ) := by
    have hi (f : C(Sphere n,ℝ)) : Integrable f (p.1 : Measure _) :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h := norm_integral_le_of_norm_le_const (μ := (p.1 : Measure _))
      (f := fun x => p.2 x-g x) (C := ‖p.2-g‖) (Eventually.of_forall ((p.2-g).norm_coe_le_norm))
    change ‖_ - _‖ ≤ _
    rw [← integral_sub (hi _) (hi _),← ENNReal.coe_toReal,FiniteMeasure.ennreal_mass]
    exact h
  have cont : Continuous (fun p : T => ‖p.2-g‖ * (p.1.mass : ℝ)) :=
    (continuous_snd.sub continuous_const).norm.mul
      (NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp continuous_fst))
  have herr : Tendsto err (𝓝 (μ,g)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) bound (by simpa using cont.tendsto (μ,g))
  have hg := ((FiniteMeasure.continuous_integral_continuousMap g).comp
    (continuous_fst : Continuous (Prod.fst : T → FiniteMeasure (Sphere n)))).tendsto (μ,g)
  change Tendsto (fun p : T => ∫ u, p.2 u ∂p.1) (𝓝 (μ,g)) (𝓝 (∫ u, g u ∂μ))
  simpa [err,Function.comp_def] using herr.add hg

/-- If a finite-dimensional family of continuous functions restricts injectively to the
support of a finite measure, the squared integral controls the squared uniform norm
with one positive constant throughout a weak neighborhood of that measure. -/
theorem eventually_trace_norm_lower (D : Submodule ℝ C(Sphere n,ℝ)) [FiniteDimensional ℝ D]
    (μ : FiniteMeasure (Sphere n))
    (faithful : ∀ f : D, (∀ u ∈ (μ : Measure _).support, f.val u = 0) → f = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ ν : FiniteMeasure (Sphere n) in 𝓝 μ, ∀ f : D,
      c * ‖f‖^2 ≤ ∫ u, (f.val u)^2 ∂ν := by
  let S := Metric.sphere (0 : D) 1
  let E (ν : FiniteMeasure (Sphere n)) (f : D) := ∫ u, (f.val u)^2 ∂ν
  let H := {p : (FiniteMeasure (Sphere n) × ℝ) × S | E p.1.1 p.2.val ≤ p.1.2}
  have he : Continuous fun p : (FiniteMeasure (Sphere n) × ℝ) × S => E p.1.1 p.2.val := by
    let q (p : (FiniteMeasure (Sphere n) × ℝ) × S) : FiniteMeasure (Sphere n) × C(Sphere n,ℝ) :=
      (p.1.1,p.2.val.val^2)
    have cq : Continuous q := (continuous_fst.comp continuous_fst).prodMk
      (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd).pow 2)
    simpa only [q,Function.comp_def,ContinuousMap.pow_apply,E] using
      (continuous_joint_sphere_integral (n := n)).comp cq
  have closedH : IsClosed H := isClosed_le he (continuous_snd.comp continuous_fst)
  have closedImage := isClosedMap_fst_of_compactSpace H closedH
  have outside : (μ,(0:ℝ)) ∈ (Prod.fst '' H)ᶜ := by
    rintro ⟨⟨p,f⟩,hf,hp⟩
    change p = (μ,0) at hp
    subst p
    have hc : Continuous fun u => (f.val.val u)^2 := f.val.val.continuous.pow 2
    have heq : E μ f.val = 0 := hf.antisymm (integral_nonneg fun _ => sq_nonneg _)
    have ha := (integral_eq_zero_iff_of_nonneg (μ := (μ : Measure _)) (fun _ => sq_nonneg _)
        (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp heq
    have hs := Measure.support_subset_of_isClosed (isClosed_eq hc continuous_const) ha
    have hz := faithful f.val (fun u hu => sq_eq_zero_iff.mp (hs hu))
    have hn := mem_sphere_zero_iff_norm.mp f.property
    simpa [hz] using hn
  obtain ⟨U,hU,V,hV,hsub⟩ := mem_nhds_prod_iff.mp (closedImage.isOpen_compl.mem_nhds outside)
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp hV
  have hc : 0 < r/2 := half_pos hr
  have hcV : r/2 ∈ V := hrV (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hc]
    exact half_lt_self hr)
  refine ⟨r/2,hc,?_⟩
  filter_upwards [hU] with ν hν
  intro f
  by_cases hf : f = 0
  · simp [hf]
  let t : ℝ := ‖f.val‖
  have hn : 0 < t := norm_pos_iff.mpr (fun e => hf (Subtype.ext e))
  let g := t⁻¹ • f
  have hgn : ‖g‖ = 1 := by
    change ‖t⁻¹ • (f.val : C(Sphere n,ℝ))‖ = 1
    exact (norm_smul_of_nonneg (t := t⁻¹) (inv_nonneg.mpr hn.le) f.val).trans
      (inv_mul_cancel₀ hn.ne')
  have hg : r/2 ≤ E ν g := by
    by_contra! h
    exact hsub ⟨hν,hcV⟩ ⟨((ν,r/2),⟨g,mem_sphere_zero_iff_norm.mpr hgn⟩),h.le,rfl⟩
  have scale (u : Sphere n) : (g.val u)^2 = t⁻¹^2 * (f.val u)^2 := mul_pow ..
  dsimp only [E] at hg
  simp_rw [scale] at hg
  rw [integral_const_mul] at hg
  have hh := mul_le_mul_of_nonneg_left hg (sq_nonneg t)
  have heq : t^2 * (t⁻¹^2 * ∫ u, (f.val u)^2 ∂ν) = ∫ u, (f.val u)^2 ∂ν := by
    rw [← mul_assoc,← mul_pow,show t*t⁻¹ = 1 from mul_inv_cancel₀ hn.ne',one_pow,one_mul]
  calc
    (r/2)*t^2 = t^2*(r/2) := mul_comm ..
    _ ≤ ∫ u, (f.val u)^2 ∂ν := hh.trans_eq heq

end AFEquality
