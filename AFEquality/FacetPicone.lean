/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolytopalInequality

/-! The finite Alexandrov-matrix Picone identity.
The positive test need not be an eigenvector. -/

noncomputable section
open Finset Matrix
open scoped Matrix
namespace AFEquality

variable {ι : Type*} [Fintype ι]

/-- The exact defect in Picone's inequality. It is the sum of edgewise
squares of differences of the ratio of the two tests. -/
theorem facet_picone_identity (A : Matrix ι ι ℝ) (sym : A.IsSymm)
    (p f : ι → ℝ) (hp : ∀ i, 0 < p i) :
    2*((∑ i, f i^2/p i*(A *ᵥ p) i) - f ⬝ᵥ (A *ᵥ f)) =
      ∑ i, ∑ j, A i j*p i*p j*(f i/p i-f j/p j)^2 := by
  let r i := f i/p i
  have diag : ∑ i, ∑ j, A i j*p i*p j*r i^2 = ∑ i, f i^2/p i*(A *ᵥ p) i := by
    apply Finset.sum_congr rfl
    intro i _
    change _ = (f i^2/p i)*∑ j, A i j*p j
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [r]
    field_simp [(hp i).ne'] <;> ring
  have diag' : ∑ i, ∑ j, A i j*p i*p j*r j^2 = ∑ i, f i^2/p i*(A *ᵥ p) i := by
    rw [Finset.sum_comm,← diag]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [sym.apply i j]
    ring
  have cross : ∑ i, ∑ j, A i j*p i*p j*r i*r j = f ⬝ᵥ (A *ᵥ f) := by
    apply Finset.sum_congr rfl
    intro i _
    change _ = f i*∑ j, A i j*f j
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [r]
    field_simp [(hp i).ne',(hp j).ne'] <;> ring
  calc
    _ = (∑ i, ∑ j, A i j*p i*p j*r i^2) + (∑ i, ∑ j, A i j*p i*p j*r j^2)
        - 2*(∑ i, ∑ j, A i j*p i*p j*r i*r j) := by rw [diag,diag',cross]; ring
    _ = _ := by
      simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change _ = A i j*p i*p j*(r i-r j)^2
      ring

/-- The finite Picone inequality with its equality criterion. A signed
facet test attains equality exactly when its ratio to the positive test is
constant on every positive edge. Diagonal coefficients are unrestricted. -/
theorem facet_picone (A : Matrix ι ι ℝ) (sym : A.IsSymm)
    (off : ∀ i j, i ≠ j → 0 ≤ A i j) (p f : ι → ℝ) (hp : ∀ i, 0 < p i) :
    f ⬝ᵥ (A *ᵥ f) ≤ ∑ i, f i^2/p i*(A *ᵥ p) i ∧
      (f ⬝ᵥ (A *ᵥ f) = ∑ i, f i^2/p i*(A *ᵥ p) i ↔
        ∀ i j, 0 < A i j → f i/p i = f j/p j) := by
  classical
  let w (i j : ι) := A i j*p i*p j*(f i/p i-f j/p j)^2
  have nonneg (i j : ι) : 0 ≤ w i j := by
    by_cases e : i=j
    · simp [w,e]
    · exact mul_nonneg (mul_nonneg (mul_nonneg (off i j e) (hp i).le) (hp j).le) (sq_nonneg _)
  have id := facet_picone_identity A sym p f hp
  change 2*(_-_) = ∑ i, ∑ j, w i j at id
  have ge : 0 ≤ ∑ i, ∑ j, w i j := sum_nonneg fun i _ => sum_nonneg fun j _ => nonneg i j
  refine ⟨by linarith only [id,ge],?_,?_⟩
  · intro eq i j edge
    have z : ∑ i, ∑ j, w i j = 0 := by rw [← id,eq,sub_self,mul_zero]
    have one := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => nonneg i j)).mp z i (mem_univ i)
    have two := (sum_eq_zero_iff_of_nonneg (fun j _ => nonneg i j)).mp one j (mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp two).resolve_left
      (mul_pos (mul_pos edge (hp i)) (hp j)).ne'))
  · intro same
    have zero (i j : ι) : w i j = 0 := by
      by_cases e : i=j
      · simp [w,e]
      rcases (off i j e).eq_or_lt with z|edge
      · simp [w,← z]
      · simp [w,same i j edge]
    simp only [zero,sum_const_zero] at id
    linarith only [id]

end AFEquality
