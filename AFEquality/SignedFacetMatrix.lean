/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolytopalInequality

noncomputable section
namespace AFEquality.FacetMatrix
open Matrix
open scoped Matrix
variable {ι X : Type*} [Fintype ι] [DecidableEq ι]

/-- A matrix is symmetric if its bilinear form is symmetric on a cone of
support vectors whose differences span the entire coordinate space. -/
theorem isSymm_of_signed_support (M : Matrix ι ι ℝ) (s : X → ι → ℝ) (H : X)
    (realize : ∀ v : ι → ℝ, ∃ P : X, ∃ t : ℝ, v = s P - t • s H)
    (comm : ∀ P Q, s P ⬝ᵥ (M *ᵥ s Q) = s Q ⬝ᵥ (M *ᵥ s P)) : M.IsSymm := by
  classical
  have symmetric (v w : ι → ℝ) : v ⬝ᵥ (M *ᵥ w) = w ⬝ᵥ (M *ᵥ v) := by
    obtain ⟨P,t,rfl⟩ := realize v
    obtain ⟨Q,r,rfl⟩ := realize w
    simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    rw [comm P Q,comm H Q,comm P H]
    ring
  apply IsSymm.ext
  intro i j
  simpa only [Matrix.mulVec_single_one, single_dotProduct, one_mul,Matrix.col_apply] using
    symmetric (Pi.single j 1) (Pi.single i 1)

/-- Evaluating a symmetric mixed-volume form on a signed support vector
gives the signed combination of the lower-dimensional facet quadratic forms. -/
theorem quadratic_of_signed_chart (M : Matrix ι ι ℝ) (s : X → ι → ℝ) (H : X)
    (F : ι → X → X → ℝ) (h : ι → ℝ)
    (comm : ∀ P Q, s P ⬝ᵥ (M *ᵥ s Q) = s Q ⬝ᵥ (M *ᵥ s P))
    (expand : ∀ P Q, s P ⬝ᵥ (M *ᵥ s Q) = ∑ i, h i * F i P Q)
    (v : ι → ℝ) (P : X) (t : ℝ) (signed : v = s P - t • s H) :
    v ⬝ᵥ (M *ᵥ v) = ∑ i, h i * (F i P P - 2*t*F i P H + t^2*F i H H) := by
  subst v
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul,smul_eq_mul]
  rw [comm H P]
  simp only [expand,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end AFEquality.FacetMatrix
