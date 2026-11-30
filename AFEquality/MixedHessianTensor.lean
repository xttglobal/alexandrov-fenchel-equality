/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChartMixedOperator
import Mathlib.LinearAlgebra.BilinearMap

/-! The symmetric positive semidefinite measure-valued tensor of a pair of convex functions. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {m : ℕ} (W : MixedChartWindow (m+1))

/-- The quadratic with Hessian the rank-one matrix of the vector v. -/
def rankOneQuadratic (v : Space (m+1)) : W.Entry := ⟨fun x => ⟪x,v⟫^2/2,by
  refine ⟨W.convex,?_⟩
  intro x hx y hy a b ha hb hab
  simp only [inner_add_left,real_inner_smul_left,smul_eq_mul]
  have id : a*⟪x,v⟫^2 + b*⟪y,v⟫^2 - (a*⟪x,v⟫+b*⟪y,v⟫)^2 = a*b*(⟪x,v⟫-⟪y,v⟫)^2 := by
    rw [show b=1-a by linarith]; ring
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (⟪x,v⟫-⟪y,v⟫))]⟩

private def quadraticPair (v w : Space (m+1)) : W.dcSpace :=
  (1/2:ℝ) • (W.ofEntry (W.rankOneQuadratic (v+w)) - W.ofEntry (W.rankOneQuadratic v) - W.ofEntry (W.rankOneQuadratic w))

private theorem quadraticPair_apply (v w x : Space (m+1)) :
    (W.quadraticPair v w).val x = ⟪x,v⟫*⟪x,w⟫/2 := by
  change 1/2*(⟪x,v+w⟫^2/2-⟪x,v⟫^2/2-⟪x,w⟫^2/2)=_
  rw [inner_add_right]; ring

def quadraticPairMap : Space (m+1) →ₗ[ℝ] Space (m+1) →ₗ[ℝ] W.dcSpace :=
  LinearMap.mk₂ ℝ (W.quadraticPair)
    (fun a b c => Subtype.ext (funext fun x => by
      change (W.quadraticPair (a+b) c).val x = (W.quadraticPair a c).val x+(W.quadraticPair b c).val x
      simp only [W.quadraticPair_apply,inner_add_right]; ring))
    (fun r a b => Subtype.ext (funext fun x => by
      change (W.quadraticPair (r • a) b).val x = r*(W.quadraticPair a b).val x
      simp only [W.quadraticPair_apply,real_inner_smul_right]; ring))
    (fun a b c => Subtype.ext (funext fun x => by
      change (W.quadraticPair a (b+c)).val x = (W.quadraticPair a b).val x+(W.quadraticPair a c).val x
      simp only [W.quadraticPair_apply,inner_add_right]; ring))
    (fun r a b => Subtype.ext (funext fun x => by
      change (W.quadraticPair a (r • b)).val x = r*(W.quadraticPair a b).val x
      simp only [W.quadraticPair_apply,real_inner_smul_right]; ring))

theorem quadraticPairMap_apply (v w x : Space (m+1)) :
    (W.quadraticPairMap v w).val x = ⟪x,v⟫*⟪x,w⟫/2 := W.quadraticPair_apply v w x

variable (i : Fin (m+2)) (B : Fin m → W.Entry)

/-- In dimension three B consists of the two convex functions φ, ψ. Contracting the
tensor against a rank-one matrix gives the canonical mixed measure H(q_v,φ,ψ). -/
def mixedHessianTensor : Space (m+1) →ₗ[ℝ] Space (m+1) →ₗ[ℝ] SignedMeasure (Space (m+1)) :=
  W.quadraticPairMap.compr₂ (W.mixedOperator i B)

theorem mixedHessianTensor_symm (v w : Space (m+1)) : W.mixedHessianTensor i B v w = W.mixedHessianTensor i B w v := by
  apply congrArg (W.mixedOperator i B)
  apply Subtype.ext
  exact funext fun x => by
    change (W.quadraticPair v w).val x = (W.quadraticPair w v).val x
    rw [W.quadraticPair_apply,W.quadraticPair_apply,mul_comm]

theorem mixedHessianTensor_diagonal (v : Space (m+1)) : W.mixedHessianTensor i B v v =
    (W.mass i (Fin.cons (W.rankOneQuadratic v) B)).toSignedMeasure := by
  change W.mixedOperator i B (W.quadraticPair v v) = _
  rw [← W.mixedOperator_convex i B]
  apply congrArg (W.mixedOperator i B)
  exact Subtype.ext (funext fun x => by rw [W.quadraticPair_apply]; simp [ofEntry,rankOneQuadratic,pow_two])

theorem mixedHessianTensor_pos (v : Space (m+1)) {A : Set (Space (m+1))} (hA : MeasurableSet A) :
    0 ≤ W.mixedHessianTensor i B v v A := by rw [W.mixedHessianTensor_diagonal,Measure.toSignedMeasure_apply_measurable hA]; exact ENNReal.toReal_nonneg

end AFEquality.Extrusion.MixedChartWindow
