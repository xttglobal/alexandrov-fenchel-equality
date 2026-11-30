/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.Geometry
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! Mass transfer for the harmonic extension after deleting a vertex. -/

noncomputable section
open Finset Matrix
open scoped Matrix RealInnerProductSpace
namespace AFEquality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Removing a vertex leaves the support number unchanged at each direction
where some maximizer survives the deletion. This also applies to intermediate
bodies between the hull of the surviving vertices and the original polytope. -/
theorem support_eq_of_surviving_maximizer {n : ℕ} {X Z : Body n} {u : Space n}
    (sub : (Z : Set (Space n)) ⊆ (X : Set (Space n)))
    (survives : (exposedFace X u ∩ (Z : Set (Space n))).Nonempty) : h Z u = h X u := by
  obtain ⟨x, hx, hz⟩ := survives
  apply le_antisymm
  · exact (support_le Z _).mpr fun y hy => le_support X _ (sub hy)
  · exact hx.2 ▸ le_support Z (innerSL ℝ u) hz

/-- Symmetry of the Alexandrov matrix transfers the new masses to the old
ones. The old mass vanishes on the deleted rays, where the extension is
harmonic. Elsewhere the support numbers and the boundary values agree. -/
theorem deletion_preserves_pairing (A E : Matrix ι ι ℝ) (hA : A.IsSymm)
    (I : Finset ι) (x z : ι → ℝ)
    (unchanged : ∀ i ∉ I, z i = x i) (hole : ∀ i ∈ I, (A *ᵥ x) i = 0)
    (outside : ∀ b i, i ∉ I → (E *ᵥ b) i = b i)
    (harmonic : ∀ b i, i ∈ I → (A *ᵥ (E *ᵥ b)) i = 0) (b : ι → ℝ) :
    (E *ᵥ b) ⬝ᵥ (A *ᵥ z) = b ⬝ᵥ (A *ᵥ x) := by
  have swap (v w : ι → ℝ) : v ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (A *ᵥ v) := by
    simpa only [hA.eq] using dotProduct_transpose_mulVec A v w
  calc
    _ = z ⬝ᵥ (A *ᵥ (E *ᵥ b)) := swap _ _
    _ = x ⬝ᵥ (A *ᵥ (E *ᵥ b)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ I
      · simp [harmonic b i hi]
      · rw [unchanged i hi]
    _ = (E *ᵥ b) ⬝ᵥ (A *ᵥ x) := swap _ _
    _ = b ⬝ᵥ (A *ᵥ x) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ I
      · simp [hole i hi]
      · rw [outside b i hi]

/-- The transition law in a deletion step is the positive harmonic extension
matrix with its rows normalized by the extended radius. The resulting matrix
both transports every test and pulls the terminal radius-weighted mass back
to its initial value. -/
theorem deletion_transition_kernel (E : Matrix ι ι ℝ)
    (hE : ∀ i j, 0 ≤ E i j) (row : ∀ i, ∃ j, 0 < E i j)
    (τ m m' : ι → ℝ) (hτ : ∀ j, 0 < τ j)
    (pairing : ∀ b : ι → ℝ, (E *ᵥ b) ⬝ᵥ m' = b ⬝ᵥ m) :
    (∀ i, 0 < (E *ᵥ τ) i) ∧ ∃ P ∈ Matrix.rowStochastic ℝ ι,
      (∀ b : ι → ℝ, P *ᵥ (fun j => b j / τ j) = fun i => (E *ᵥ b) i / (E *ᵥ τ) i) ∧
      (fun i => m' i * (E *ᵥ τ) i) ᵥ* P = fun j => m j * τ j := by
  have pos (i : ι) : 0 < (E *ᵥ τ) i := by
    obtain ⟨j,hj⟩ := row i
    exact Finset.sum_pos' (fun k _ => mul_nonneg (hE i k) (hτ k).le)
      ⟨j,Finset.mem_univ _,mul_pos hj (hτ j)⟩
  let P : Matrix ι ι ℝ := fun i j => E i j * τ j / (E *ᵥ τ) i
  refine ⟨pos,P,mem_rowStochastic_iff_sum.mpr ⟨fun i j =>
    div_nonneg (mul_nonneg (hE i j) (hτ j).le) (pos i).le,fun i => ?_⟩,?_,?_⟩
  · simp only [P,← Finset.sum_div]
    exact div_self (pos i).ne'
  · intro b
    funext i
    change ∑ j, (E i j * τ j / (E *ᵥ τ) i) * (b j / τ j) = (∑ j, E i j * b j) / _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    field_simp [(hτ j).ne', (pos i).ne']
  · funext j
    have mass : ∑ i, E i j * m' i = m j := by
      have eq := pairing (Pi.single j 1)
      rw [Matrix.mulVec_single_one,single_one_dotProduct] at eq
      exact eq
    change ∑ i, (m' i * (E *ᵥ τ) i) * (E i j * τ j / (E *ᵥ τ) i) = _
    rw [← mass,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [(pos i).ne'] <;> ring

end AFEquality
