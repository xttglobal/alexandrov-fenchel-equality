/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic

/-! The transverse block of the mixed cofactor in a three-dimensional chord chart. -/

noncomputable section
namespace AFEquality.Extrusion.PolarPair
open Matrix

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The projection along the chord with direction `(w,1)`. -/
def projection (w : Vec 2) : Matrix (Fin 2) (Fin 3) ℝ :=
  !![1, 0, -w 0; 0, 1, -w 1]

def direction (w : Vec 2) : Vec 3 := ![w 0, w 1, 1]

/-- Entrywise cofactor, with indices in the order of the Hessian. -/
def cofactor (E : Mat 2) : Mat 2 := !![E 1 1, -E 1 0; -E 0 1, E 0 0]

def form {n : ℕ} (A : Mat n) (u v : Vec n) : ℝ := u ⬝ᵥ A *ᵥ v

def lifted (w : Vec 2) (E : Mat 2) : Mat 3 :=
  (projection w)ᵀ * cofactor E * projection w

/-- The coefficient of the polarized determinant with two fixed covectors.
The mixed Monge–Ampère normalization divides this expression by six. -/
def cofactorPair (H G : Mat 3) (u v : Vec 3) : ℝ :=
  ∑ i, ∑ j, G i j * form H (u ⨯₃ Pi.single i 1) (v ⨯₃ Pi.single j 1)

private theorem projected_cross (w : Vec 2) (a : Fin 2) (i : Fin 3) :
    projection w *ᵥ ((projection w a) ⨯₃ Pi.single i 1) =
      direction w i • ![projection w a 1, -projection w a 0] := by
  ext k
  fin_cases k <;> fin_cases a <;> fin_cases i <;>
    simp [projection, direction, cross_apply, mulVec, dotProduct, Fin.sum_univ_three]

private theorem lifted_form (w : Vec 2) (E : Mat 2) (a b : Vec 3) :
    form (lifted w E) a b = form (cofactor E) (projection w *ᵥ a) (projection w *ᵥ b) := by
  simp only [form, lifted, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]

theorem transverse_cofactor (w : Vec 2) (E : Mat 2) (A : Mat 3) (a b : Fin 2) :
    cofactorPair (lifted w E) A (projection w a) (projection w b) =
      E a b * form A (direction w) (direction w) := by
  unfold cofactorPair
  simp_rw [lifted_form, projected_cross]
  have entry (i j : Fin 3) :
      form (cofactor E)
        (direction w i • ![projection w a 1, -projection w a 0])
        (direction w j • ![projection w b 1, -projection w b 0]) =
      E a b * direction w i * direction w j := by
    fin_cases a <;> fin_cases b <;>
      simp [form, projection, cofactor, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  simp_rw [entry]
  simp only [form, mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end AFEquality.Extrusion.PolarPair
