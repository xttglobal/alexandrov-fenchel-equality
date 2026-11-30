/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolarPairAnnihilationAlgebra
import AFEquality.WallEdgeTensor
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-! Reconstruction of a symmetric Hessian from its horizontal block in
horizontal-first coordinates. -/

noncomputable section
namespace AFEquality.ChordHessianKernel
open Matrix MeasureTheory AFEquality.Extrusion.PolarPair

def horizontal (A : Mat 3) : Mat 2 := fun i j => A i.castSucc j.castSucc

theorem reconstruct (A : Mat 3) (w : Vec 2) (hs : A.IsSymm)
    (hk : A *ᵥ direction w = 0) :
    A = (projection w)ᵀ * horizontal A * projection w := by
  have col (j : Fin 3) : A j 2 = -(A j 0*w 0+A j 1*w 1) := by
    have h := congrFun hk j
    simp [mulVec,dotProduct,direction,Fin.sum_univ_three] at h
    linarith
  have row (j : Fin 3) : A 2 j = -(w 0*A 0 j+w 1*A 1 j) := by
    rw [hs.apply j 2,col,← hs.apply j 0,← hs.apply j 1]
    ring
  have diag := col 2
  rw [row 0,row 1] at diag
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projection,horizontal,Matrix.mul_apply,Fin.sum_univ_two,diag,row 0,row 1,col 0,col 1] <;> ring

/-- An almost-everywhere kernel identity suffices even when the measure
dominating the Hessian is singular with respect to volume. -/
theorem reconstruct_measure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (H : Fin 3 → Fin 3 → SignedMeasure X) (M : X → Mat 3) (w : X → Vec 2)
    (density : ∀ i j, H i j = μ.withDensityᵥ (fun x => M x i j))
    (symm : ∀ᵐ x ∂μ, (M x).IsSymm) (kernel : ∀ᵐ x ∂μ, M x *ᵥ direction (w x) = 0)
    (i j : Fin 3) :
    H i j = μ.withDensityᵥ (fun x =>
      ((projection (w x))ᵀ * horizontal (M x) * projection (w x)) i j) := by
  rw [density]
  apply WithDensityᵥEq.congr_ae
  filter_upwards [symm,kernel] with x hs hk
  exact congrArg (fun B : Mat 3 => B i j) (reconstruct _ _ hs hk)

end AFEquality.ChordHessianKernel
