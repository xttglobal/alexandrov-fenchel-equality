/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallEdgeTensor
import AFEquality.WallEdgeLayer
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Passing from a tensor on a chart to the normal flux identity. -/

noncomputable section
namespace AFEquality.WallEdge
open Set Filter MeasureTheory
open scoped Topology ContDiff

private theorem mul_test_integrable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {f g : X → ℝ} (hf : Integrable f μ)
    (cg : Continuous g) (hg : HasCompactSupport g) : Integrable (fun x => f x*g x) μ := by
  obtain ⟨C,hC⟩ := hg.exists_bound_of_continuous cg
  exact hf.mul_bdd cg.aestronglyMeasurable (ae_of_all _ hC)

/-- Testing a signed measure specified by an integrable density agrees
with the ordinary integral of the density times the test function. -/
theorem integral_density_test {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {f g : X → ℝ} (hf : Integrable f μ)
    (cg : Continuous g) (hg : HasCompactSupport g) :
    (∫ᵛ x, g x ∂•(μ.withDensityᵥ f)) = ∫ x, f x*g x ∂μ := by
  let μp := μ.withDensity fun x => ENNReal.ofReal (f x)
  let μn := μ.withDensity fun x => ENNReal.ofReal (-f x)
  letI : IsFiniteMeasure μp := isFiniteMeasure_withDensity_ofReal hf.2
  letI : IsFiniteMeasure μn := isFiniteMeasure_withDensity_ofReal hf.neg.2
  have conv (ν : Measure X) [IsFiniteMeasure ν] : ν.toSignedMeasure.Integrable g := by
    simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using
      cg.integrable_of_hasCompactSupport (μ := ν) hg
  have flip : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) =
      (ContinuousLinearMap.lsmul ℝ ℝ).flip := by ext; exact mul_comm _ _
  rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hf,
    VectorMeasure.integral_sub_vectorMeasure (conv μp) (conv μn),flip,
    VectorMeasure.integral_toSignedMeasure,VectorMeasure.integral_toSignedMeasure]
  dsimp only [μp,μn]
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) g,
    integral_withDensity_eq_integral_toReal_smul₀ (f := fun x => ENNReal.ofReal (-f x))
      hf.aestronglyMeasurable.aemeasurable.neg.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) g]
  simp only [ENNReal.toReal_ofReal',smul_eq_mul]
  rw [← integral_sub (mul_test_integrable hf.pos_part cg hg) (mul_test_integrable hf.neg_part cg hg)]
  apply integral_congr_ae
  filter_upwards with x
  rcases le_total (f x) 0 with h|h <;> simp [max_eq_left,max_eq_right,h,neg_nonneg,neg_nonpos]

/-- The normal row of the divergence equation gives the test identity used
in the sharp layer estimate. The entries b and c are the Radon–Nikodým
densities of the mixed and normal components with respect to μ. -/
theorem normal_flux_test (μ : Measure (Space 2)) (T : Tensor 2) {O : Set (Space 2)}
    (div : DivergenceFreeOn T O) {b c : Space 2 → ℝ} (ib : Integrable b μ) (ic : Integrable c μ)
    (hb : T 1 0 = μ.withDensityᵥ b) (hc : T 1 1 = μ.withDensityᵥ c)
    {η : Space 2 → ℝ} (test : TestOn O η) {φ : ℝ → ℝ} (sφ : ContDiff ℝ ∞ φ) :
    (∫ x, deriv φ (x 1)*(η x^2*c x) + 2*φ (x 1)*
      (η x*(b x*partialD 0 η x+c x*partialD 1 η x)) ∂μ) = 0 := by
  let t : Space 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  let f (x : Space 2) := η x * (η x * φ (t x))
  have hf : TestOn O f := ⟨test.1.mul (test.1.mul (sφ.comp t.contDiff)),
    test.2.1.mul_right, tsupport_mul_subset_left.trans test.2.2⟩
  have id := div 1 f hf
  rw [action,Fin.sum_univ_two,hb,hc,integral_density_test ib (hf.partialD 0).1.continuous
    (hf.partialD 0).2.1,integral_density_test ic (hf.partialD 1).1.continuous (hf.partialD 1).2.1,
    ← integral_add (mul_test_integrable ib (hf.partialD 0).1.continuous (hf.partialD 0).2.1)
      (mul_test_integrable ic (hf.partialD 1).1.continuous (hf.partialD 1).2.1)] at id
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) id
  have dt := (sφ.differentiable (by decide) (t x)).hasDerivAt.comp_hasFDerivAt x t.hasFDerivAt
  have dη := (test.1.differentiable (by decide) x).hasFDerivAt
  have d := (dη.mul (dη.mul dt)).fderiv
  change fderiv ℝ f x = _ at d
  simp only [partialD,d,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  have e₀ : t (axis 0) = 0 := by simp [t,axis,EuclideanSpace.single_apply]
  have e₁ : t (axis 1) = 1 := by simp [t,axis,EuclideanSpace.single_apply]
  change _ = b x * (η x * (η x * (deriv φ (t x) * t (axis 0)) +
      φ (t x)*fderiv ℝ η x (axis 0)) + (η x*φ (t x))*fderiv ℝ η x (axis 0)) +
    c x * (η x * (η x * (deriv φ (t x) * t (axis 1)) +
      φ (t x)*fderiv ℝ η x (axis 1)) + (η x*φ (t x))*fderiv ℝ η x (axis 1))
  rw [e₀,e₁]
  dsimp only [t,EuclideanSpace.coe_proj]
  ring

/-- The boundary layer estimate in Radon–Nikodým coordinates for a
finite chart window. The weak-divergence hypothesis uses the signed
tensor itself, and positivity is the usual pointwise PSD condition on
its density. -/
theorem normal_layer_integrals (μ : Measure (Space 2)) (T : Tensor 2) {O : Set (Space 2)} (d : ℝ)
    (div : DivergenceFreeOn T O) (half : ∀ᵐ x ∂μ, d ≤ x 1)
    {a b c : Space 2 → ℝ} (ia : Integrable a μ) (ib : Integrable b μ) (ic : Integrable c μ)
    (hb : T 1 0 = μ.withDensityᵥ b) (hc : T 1 1 = μ.withDensityᵥ c)
    (psd : ∀ᵐ x ∂μ, ∀ p q : ℝ, 0 ≤ a x*p^2+2*b x*p*q+c x*q^2)
    {η : Space 2 → ℝ} (test : TestOn O η) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x => η x^2*c x) μ ∧
    Integrable (fun x => a x*(partialD 0 η x)^2 + 2*b x*partialD 0 η x*partialD 1 η x +
      c x*(partialD 1 η x)^2) μ ∧
    (∫ x in {x : Space 2 | x 1-d ≤ r}, η x^2*c x ∂μ) ≤
      4*r^2 * ∫ x in {x : Space 2 | x 1-d ≤ r},
        (a x*(partialD 0 η x)^2 + 2*b x*partialD 0 η x*partialD 1 η x +
          c x*(partialD 1 η x)^2) ∂μ := by
  let g := partialD 0 η
  let h := partialD 1 η
  have cg := (test.partialD 0).1.continuous
  have ch := (test.partialD 1).1.continuous
  have sg := (test.partialD 0).2.1
  have sh := (test.partialD 1).2.1
  have cn := test.1.continuous
  have sn := test.2.1
  have nInt := mul_test_integrable ic (cn.mul cn) (sn.mul_left (f := η))
  have mInt := mul_test_integrable ((mul_test_integrable ib cg sg).add
    (mul_test_integrable ic ch sh)) cn sn
  have yInt := ((mul_test_integrable ia (cg.mul cg) (sg.mul_left (f := g))).add
    (mul_test_integrable (ib.const_mul 2) (cg.mul ch) (sh.mul_left (f := g)))).add
      (mul_test_integrable ic (ch.mul ch) (sh.mul_left (f := h)))
  have inN : Integrable (fun x => η x^2*c x) μ := by
    convert nInt using 1; ext x; dsimp; ring
  have inM : Integrable (fun x => η x*(b x*g x+c x*h x)) μ := by
    convert mInt using 1; ext x; dsimp [g,h]; ring
  have inY : Integrable (fun x => a x*(g x)^2+2*b x*g x*h x+c x*(h x)^2) μ :=
    yInt.congr (ae_of_all _ fun x => by dsimp [g,h]; ring)
  have mt : Measurable (fun x : Space 2 => x 1 - d) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable.sub_const _
  have est := normal_layer_of_weak_tests μ (fun x : Space 2 => x 1-d) _ _ _
    mt (half.mono fun _ h => sub_nonneg.mpr h) inN inM inY
    (by
      filter_upwards [psd] with x hx
      refine ⟨?_,hx _ _,?_⟩
      · simpa [mul_comm] using hx 0 (η x)
      · intro p q
        convert hx (q*g x) (p*η x+q*h x) using 1 <;> ring)
    (fun φ smooth => by
      simpa only [deriv_comp_sub_const] using normal_flux_test μ T div ib ic hb hc test
        (φ := fun t => φ (t-d)) (smooth.comp (contDiff_id.sub contDiff_const))) hr
  exact ⟨inN,inY,est⟩

/-- The closed-layer estimate with its normal component tested directly as a signed measure. -/
theorem normal_layer (μ : Measure (Space 2)) (T : Tensor 2) {O : Set (Space 2)} (d : ℝ)
    (div : DivergenceFreeOn T O) (half : ∀ᵐ x ∂μ, d ≤ x 1)
    {a b c : Space 2 → ℝ} (ia : Integrable a μ) (ib : Integrable b μ) (ic : Integrable c μ)
    (hb : T 1 0 = μ.withDensityᵥ b) (hc : T 1 1 = μ.withDensityᵥ c)
    (psd : ∀ᵐ x ∂μ, ∀ p q : ℝ, 0 ≤ a x*p^2+2*b x*p*q+c x*q^2)
    {η : Space 2 → ℝ} (test : TestOn O η) {r : ℝ} (hr : 0 < r) :
    (∫ᵛ x in {x : Space 2 | x 1-d ≤ r}, η x^2 ∂•(T 1 1)) ≤
      4*r^2 * ∫ x in {x : Space 2 | x 1-d ≤ r},
        (a x*(partialD 0 η x)^2 + 2*b x*partialD 0 η x*partialD 1 η x +
          c x*(partialD 1 η x)^2) ∂μ := by
  have est := (normal_layer_integrals μ T d div half ia ib ic hb hc psd test hr).2.2
  have mt := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable.sub_const d
  have cn := test.1.continuous
  have sn := test.2.1
  let A := {x : Space 2 | x 1-d ≤ r}
  have ms : MeasurableSet A := measurableSet_le mt measurable_const
  have cut : (T 1 1).restrict A = (μ.restrict A).withDensityᵥ c := by
    rw [hc]
    ext J mj
    rw [VectorMeasure.restrict_apply _ ms mj,withDensityᵥ_apply ic (mj.inter ms),
      withDensityᵥ_apply ic.integrableOn mj,Measure.restrict_restrict mj]
  change (∫ᵛ x, η x^2 ∂•((T 1 1).restrict A)) ≤ _
  rw [cut,integral_density_test (μ := μ.restrict A) (g := fun x => η x^2) ic.integrableOn
    (cn.pow 2) (by simp only [pow_two]; exact sn.mul_left (f := η))]
  simpa only [mul_comm (c _) (_^2)] using est

end AFEquality.WallEdge
