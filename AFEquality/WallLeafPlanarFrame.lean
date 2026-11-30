/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallLeafPlanar
import AFEquality.ScalarDensityIntegral
import Mathlib.Analysis.InnerProductSpace.CanonicalTensor
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap

/-! Orthogonal change of frame for the weak column divergence. -/

noncomputable section
namespace AFEquality.Extrusion.WallLeaf
open Set MeasureTheory MixedChartWindow
open scoped TensorProduct

variable {n : ℕ}
private abbrev basisVec (a : Fin n) : Space n := EuclideanSpace.single a 1

private theorem derivative_integrable (f : Space n → ℝ) (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (v : Space n) (μ : SignedMeasure (Space n)) :
    μ.Integrable (fun x => fderiv ℝ f x v) := by
  letI := signed_variation_finite μ
  exact ((hf.continuous_fderiv (by decide)).clm_apply continuous_const).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)

private def gradientIntegral (f : Space n → ℝ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (L : Space n →ₗ[ℝ] SignedMeasure (Space n)) : Space n →ₗ[ℝ] Space n →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun (v w : Space n) => ∫ᵛ x, fderiv ℝ f x v ∂•(L w))
    (fun a b c => by
      simp only [map_add]
      exact VectorMeasure.integral_fun_add (derivative_integrable f hf hc a _) (derivative_integrable f hf hc b _))
    (fun r a b => by simp only [map_smul]; exact VectorMeasure.integral_fun_smul ..)
    (fun a b c => by rw [map_add,VectorMeasure.integral_add_vectorMeasure
      (derivative_integrable f hf hc a _) (derivative_integrable f hf hc a _)])
    (fun r a b => by rw [map_smul,VectorMeasure.integral_smul_vectorMeasure])

private theorem sum_basis_rotate (B : Space n →ₗ[ℝ] Space n →ₗ[ℝ] ℝ)
    (R : Space n ≃ₗᵢ[ℝ] Space n) :
    (∑ a, B (R (basisVec a)) (R (basisVec a))) = ∑ a, B (basisVec a) (basisVec a) := by
  let u := EuclideanSpace.basisFun (Fin n) ℝ
  have e := (InnerProductSpace.canonicalCovariantTensor_eq_sum (Space n) (u.map R)).symm.trans
    (InnerProductSpace.canonicalCovariantTensor_eq_sum (Space n) u)
  have h := congrArg (TensorProduct.lift B) e
  simpa [u,basisVec] using h

private theorem div_vector {O : Set (Space n)}
    (T : Space n →ₗ[ℝ] Space n →ₗ[ℝ] SignedMeasure (Space n))
    (div : ColumnDivergenceFree O (fun v w => T v w))
    (f : Space n → ℝ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (inc : tsupport f ⊆ O)
    (v : Space n) : ∑ a, (∫ᵛ x, fderiv ℝ f x (basisVec a) ∂•(T (basisVec a) v)) = 0 := by
  have repr : ∑ j, v j • basisVec j = v := by
    simpa [basisVec] using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  conv_lhs => rw [← repr]
  simp only [map_sum,map_smul,VectorMeasure.integral_finsetSum_vectorMeasure
    (fun _ _ => derivative_integrable f hf hc _ _),VectorMeasure.integral_smul_vectorMeasure,smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,div f hf hc inc,mul_zero,Finset.sum_const_zero,basisVec]

def frameTensor (e : Space n ≃ᵃⁱ[ℝ] Space n)
    (T : Space n →ₗ[ℝ] Space n →ₗ[ℝ] SignedMeasure (Space n)) (v w : Space n) :=
  (T (e.linearIsometryEquiv v) (e.linearIsometryEquiv w)).map e.symm

theorem divergence_frame (e : Space n ≃ᵃⁱ[ℝ] Space n)
    (T : Space n →ₗ[ℝ] Space n →ₗ[ℝ] SignedMeasure (Space n))
    {O : Set (Space n)} (div : ColumnDivergenceFree O (fun v w => T v w)) :
    ColumnDivergenceFree (e ⁻¹' O) (frameTensor e T) := by
  intro f hf hc inc b
  let R := e.linearIsometryEquiv
  let g := f ∘ e.symm
  let E := e.symm.toContinuousAffineEquiv.toContinuousAffineMap
  have hg : ContDiff ℝ 1 g := hf.comp E.contDiff
  have cg : HasCompactSupport g := hc.comp_homeomorph e.symm.toHomeomorph
  have sg : tsupport g ⊆ O := by
    have eq := tsupport_comp_eq_preimage f e.symm.toHomeomorph
    rw [show tsupport g = _ from eq]
    intro x hx
    simpa using inc hx
  have deriv (x v : Space n) : fderiv ℝ g x (R v) = fderiv ℝ f (e.symm x) v := by
    have comp := (((hf.differentiable (by decide)) (E x)).hasFDerivAt.comp x E.hasFDerivAt).fderiv
    change fderiv ℝ (f ∘ E) x (R v) = _
    rw [comp]
    change fderiv ℝ f (e.symm x) (R.symm (R v)) = _
    rw [R.symm_apply_apply]
  let L := T.flip (R (basisVec b))
  let B := gradientIntegral g hg cg L
  have moved (a : Fin n) :
      (∫ᵛ x, fderiv ℝ f x (basisVec a) ∂•(frameTensor e T (basisVec a) (basisVec b))) =
        B (R (basisVec a)) (R (basisVec a)) := by
    have mapInt : (∫ᵛ x, fderiv ℝ f x (basisVec a) ∂•(frameTensor e T (basisVec a) (basisVec b))) =
        ∫ᵛ x, fderiv ℝ f (e.symm x) (basisVec a) ∂•(T (R (basisVec a)) (R (basisVec b))) :=
      e.symm.toHomeomorph.measurableEmbedding.integral_map_vectorMeasure
    rw [mapInt]
    change _ = ∫ᵛ x, fderiv ℝ g x (R (basisVec a)) ∂•(T (R (basisVec a)) (R (basisVec b)))
    simp only [deriv]
  change (∑ a, ∫ᵛ x, fderiv ℝ f x (basisVec a) ∂•(frameTensor e T (basisVec a) (basisVec b))) = 0
  simp_rw [moved]
  rw [sum_basis_rotate]
  exact div_vector T div g hg cg sg (R (basisVec b))

/-- Planar reduction in any orthonormal affine frame. The support condition on the
tensor is stated after expressing its coefficients in that frame. -/
theorem planar_reduction_frame (e : Space 3 ≃ᵃⁱ[ℝ] Space 3)
    (T : Space 3 →ₗ[ℝ] Space 3 →ₗ[ℝ] SignedMeasure (Space 3)) {O : Set (Space 3)}
    (ho : IsOpen O) (div : ColumnDivergenceFree O (fun v w => T v w))
    (carried : ∀ a b : Fin 3, (T (e.linearIsometryEquiv (basisVec a)) (e.linearIsometryEquiv (basisVec b))).restrict
      (e '' range plane) = T (e.linearIsometryEquiv (basisVec a)) (e.linearIsometryEquiv (basisVec b))) :
    (∀ b : Fin 3, (T (e.linearIsometryEquiv normal) (e.linearIsometryEquiv (basisVec b))).restrict O = 0) ∧
    ColumnDivergenceFree (plane ⁻¹' (e ⁻¹' O)) (planarBlock (frameTensor e T)) := by
  let S := frameTensor e T
  have op := ho.preimage e.continuous
  have cut (a b : Fin 3) : (S (basisVec a) (basisVec b)).restrict (range plane) = S (basisVec a) (basisVec b) := by
    unfold S frameTensor
    rw [VectorMeasure.restrict_map _ e.symm.continuous.measurable plane_embedding.isClosed_range.measurableSet]
    change ((T _ _).restrict (e.toHomeomorph.symm ⁻¹' range plane)).map _ = _
    rw [← e.toHomeomorph.image_eq_preimage_symm]
    exact congrArg (fun s : SignedMeasure (Space 3) => s.map e.symm) (carried a b)
  have df := divergence_frame e T div
  refine ⟨fun b => ?_,planar_divergence op S cut df⟩
  have z := normal_zero op S cut df b
  ext A ma
  have mm := ma.preimage e.continuous.measurable
  have val := congrArg (fun s : SignedMeasure (Space 3) => s (e ⁻¹' A)) z
  rw [VectorMeasure.restrict_apply _ op.measurableSet mm,_root_.zero_apply] at val
  change (T _ _).map e.symm _ = 0 at val
  rw [VectorMeasure.map_apply _ e.symm.continuous.measurable (mm.inter op.measurableSet)] at val
  simpa [VectorMeasure.restrict_apply _ ho.measurableSet ma,Set.preimage_inter,Set.preimage_preimage,
    Function.comp_def] using val

end AFEquality.Extrusion.WallLeaf
