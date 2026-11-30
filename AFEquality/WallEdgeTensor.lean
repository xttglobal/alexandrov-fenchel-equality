/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MixedVolume
import AFEquality.Subgradients
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Smooth tests for matrix-valued signed measures on bounded chart windows. -/

noncomputable section
namespace AFEquality.WallEdge
open Set MeasureTheory
open scoped ContDiff

abbrev Tensor (n : ℕ) := Fin n → Fin n → SignedMeasure (Space n)

def axis {n : ℕ} (i : Fin n) : Space n := EuclideanSpace.single i 1

def partialD {n : ℕ} (i : Fin n) (f : Space n → ℝ) (x : Space n) : ℝ :=
  fderiv ℝ f x (axis i)

def TestOn {n : ℕ} (O : Set (Space n)) (f : Space n → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ O

def action {n : ℕ} (T : Tensor n) (i : Fin n) (f : Space n → ℝ) : ℝ :=
  ∑ j, ∫ᵛ x, partialD j f x ∂•(T i j)

/-- Testing one row at a time is equivalent to testing compactly supported vector fields. -/
def DivergenceFreeOn {n : ℕ} (T : Tensor n) (O : Set (Space n)) : Prop :=
  ∀ (i : Fin n) (f : Space n → ℝ), TestOn O f → action T i f = 0

def restrict {n : ℕ} (T : Tensor n) (s : Set (Space n)) : Tensor n :=
  fun i j => (T i j).restrict s

theorem variation_finite {X : Type*} [MeasurableSpace X] (μ : SignedMeasure X) :
    IsFiniteMeasure μ.variation := by
  let J := μ.toJordanDecomposition
  have le : μ.variation ≤ J.posPart + J.negPart := by
    calc μ.variation = (J.posPart.toSignedMeasure - J.negPart.toSignedMeasure).variation :=
            congrArg _ μ.toSignedMeasure_toJordanDecomposition.symm
         _ ≤ _ := by simpa using (VectorMeasure.variation_sub_le
           (μ := J.posPart.toSignedMeasure) (ν := J.negPart.toSignedMeasure))
  exact isFiniteMeasure_of_le _ le

theorem TestOn.partialD {n : ℕ} {O : Set (Space n)} {f : Space n → ℝ} (h : TestOn O f)
    (i : Fin n) : TestOn O (partialD i f) :=
  ⟨(h.1.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiff_const,
    h.2.1.fderiv_apply ℝ _, (tsupport_fderiv_apply_subset ℝ _).trans h.2.2⟩

theorem TestOn.integrable_partialD {n : ℕ} {O : Set (Space n)} {f : Space n → ℝ}
    (h : TestOn O f) (i : Fin n) (μ : SignedMeasure (Space n)) :
    μ.Integrable (WallEdge.partialD i f) := by
  letI := variation_finite μ
  exact (h.partialD i).1.continuous.integrable_of_hasCompactSupport (h.partialD i).2.1

theorem partialD_comm {n : ℕ} {f : Space n → ℝ} (h : ContDiff ℝ ∞ f) (i j : Fin n) :
    partialD i (partialD j f) = partialD j (partialD i f) := by
  have d := (h.fderiv_right (by simp : ∞ + 1 ≤ ∞)).differentiable (by simp)
  funext x
  have eval (a b : Fin n) : partialD a (partialD b f) x =
      fderiv ℝ (fderiv ℝ f) x (axis a) (axis b) := by
    unfold partialD
    rw [fderiv_clm_apply (d x) (differentiableAt_const (axis b))]
    simp
  rw [eval,eval]
  exact h.contDiffAt.isSymmSndFDerivAt (by simp; decide) _ _

def IsHessianOn {n : ℕ} (H : Tensor n) (U : Space n → ℝ) (O : Set (Space n)) : Prop :=
  ∀ i j f, TestOn O f → (∫ᵛ x, f x ∂•(H i j)) =
    ∫ x, U x * partialD i (partialD j f) x

/-- The adjugate in the oriented orthonormal coordinate frame. -/
def cofactor (H : Tensor 2) : Tensor 2 :=
  ![![H 1 1, -(H 1 0)], ![-(H 0 1), H 0 0]]

/-- Commuting the derivatives on the scalar test gives the
distributional divergence identity, including for singular Hessian measures. -/
theorem IsHessianOn.cofactor_divergenceFree {H : Tensor 2} {U : Space 2 → ℝ}
    {O : Set (Space 2)} (h : IsHessianOn H U O) : DivergenceFreeOn (cofactor H) O := by
  intro i f hf
  fin_cases i <;> rw [action, Fin.sum_univ_two]
  · change (∫ᵛ x, partialD 0 f x ∂•(H 1 1)) + (∫ᵛ x, partialD 1 f x ∂•(-(H 1 0))) = 0
    rw [VectorMeasure.integral_neg_vectorMeasure,h 1 1 _ (hf.partialD 0), h 1 0 _ (hf.partialD 1), partialD_comm hf.1 1 0]
    exact add_neg_cancel _
  · change (∫ᵛ x, partialD 0 f x ∂•(-(H 0 1))) + (∫ᵛ x, partialD 1 f x ∂•(H 0 0)) = 0
    rw [VectorMeasure.integral_neg_vectorMeasure,h 0 1 _ (hf.partialD 0), h 0 0 _ (hf.partialD 1), partialD_comm hf.1 1 0]
    exact neg_add_cancel _

/-- Passing from a closed half-plane to the opposite open half-plane. -/
theorem DivergenceFreeOn.restrict_compl {n : ℕ} {T : Tensor n} {O s : Set (Space n)}
    (h : DivergenceFreeOn T O) (hs : MeasurableSet s)
    (hcut : DivergenceFreeOn (restrict T s) O) : DivergenceFreeOn (restrict T sᶜ) O := by
  intro i f hf
  have split : action (restrict T s) i f + action (restrict T sᶜ) i f = action T i f := by
    unfold action restrict
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact VectorMeasure.setIntegral_add_compl hs (hf.integrable_partialD j (T i j))
  simpa [hcut i f hf, h i f hf] using split

/-- The whole convex subdifferential is constant on the relative
interior of an affine piece. This also applies to an open edge. -/
theorem subgradOn_eq_on_affine_edge {n : ℕ} {Ω e : Set (Space n)} (ho : IsOpen Ω)
    (he : e ⊆ Ω) {U : Space n → ℝ} (hc : ConvexOn ℝ Ω U) (a : Space n →L[ℝ] ℝ) (b : ℝ)
    (ha : EqOn U (fun z => a z+b) e) {x y : Space n}
    (hx : x ∈ intrinsicInterior ℝ e) (hy : y ∈ intrinsicInterior ℝ e) :
    subgradOn Ω U x = subgradOn Ω U y := by
  apply Subset.antisymm
  · exact fun _ hp => (subgradOn_saturates_affine_piece ho he hc a b ha hx hp y
      ⟨subset_closure (intrinsicInterior_subset hy), he (intrinsicInterior_subset hy)⟩).2
  · exact fun _ hp => (subgradOn_saturates_affine_piece ho he hc a b ha hy hp x
      ⟨subset_closure (intrinsicInterior_subset hx), he (intrinsicInterior_subset hx)⟩).2

end AFEquality.WallEdge
