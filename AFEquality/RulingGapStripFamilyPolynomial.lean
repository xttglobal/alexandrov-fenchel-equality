/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapStripPolynomial
import AFEquality.RuledQuadricSplitForm

/-! The projective determinant from the skew-line construction, expressed
as a nonzero ordinary affine quadratic for the strip estimates. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Parabolic

private def affineForm (a : Fin 4 → ℝ) (x : Space 3) :=
  a 0+a 1*x 0+a 2*x 1+a 3*x 2

private def productCoefficients (a b : Fin 4 → ℝ) : Fin 10 → ℝ :=
  ![a 0*b 0,a 1*b 0+a 0*b 1,a 2*b 0+a 0*b 2,a 3*b 0+a 0*b 3,
    a 1*b 1,a 1*b 2+a 2*b 1,a 1*b 3+a 3*b 1,a 2*b 2,a 2*b 3+a 3*b 2,a 3*b 3]

private theorem productCoefficients_eval (a b : Fin 4 → ℝ) (x : Space 3) :
    affineQuadratic (productCoefficients a b) x = affineForm a x*affineForm b x := by
  simp [affineQuadratic,productCoefficients,affineForm]
  ring

private def affineCoordinates (f : Homogeneous →ₗ[ℝ] ℝ) : Fin 4 → ℝ :=
  ![f (0,1),f (xyz 1 0 0,0),f (xyz 0 1 0,0),f (xyz 0 0 1,0)]

private theorem affineCoordinates_eval (f : Homogeneous →ₗ[ℝ] ℝ) (x : Space 3) :
    affineForm (affineCoordinates f) x=f (x,1) := by
  have coordinates : ((x,1) : Homogeneous)=(0,1)+x 0 • (xyz 1 0 0,0)+x 1 • (xyz 0 1 0,0)+x 2 • (xyz 0 0 1,0) := by
    apply Prod.ext
    · ext i
      fin_cases i <;> simp [PiLp.add_apply,PiLp.smul_apply]
    · simp
  rw [coordinates,map_add,map_add,map_add,map_smul,map_smul,map_smul]
  simp [affineForm,affineCoordinates,mul_comm]

private def coordMap (i : Fin 3) : Homogeneous →ₗ[ℝ] ℝ where
  toFun p := p.1 i
  map_add' _ _ := by simp
  map_smul' _ _ := by simp [PiLp.smul_apply]

private theorem splitForm_smul (a : ℝ) (p : Homogeneous) :
    splitForm (a • p)=a^2*splitForm p := by
  simp [splitForm,PiLp.smul_apply]
  ring

private theorem splitForm_parallelogram (p q : Homogeneous) :
    splitForm (p+q)+splitForm (p-q)=2*splitForm p+2*splitForm q := by
  simp [splitForm,PiLp.add_apply,PiLp.sub_apply]
  ring

/-- The quadric defined by an invertible homogeneous coordinate change
contains no entire affine chart. -/
theorem splitForm_nonzero_on_affine_chart (M : Transformation) :
    ∃ x : Space 3, splitForm (M (x,1)) ≠ 0 := by
  by_contra! zero
  have finite (p : Homogeneous) (nz : p.2≠0) : splitForm (M p)=0 := by
    have rep : p=p.2 • (p.2⁻¹ • p.1,1) := by
      apply Prod.ext
      · simp [smul_smul,nz]
      · simp
    calc splitForm (M p) = splitForm (M (p.2 • (p.2⁻¹ • p.1,1))) := congrArg (fun q => splitForm (M q)) rep
         _ = _ := by rw [map_smul,splitForm_smul,zero,mul_zero]
  have all (p : Homogeneous) : splitForm (M p)=0 := by
    by_cases nz : p.2=0
    · let e : Homogeneous := (0,1)
      have plus := finite (p+e) (by simp [e,nz])
      have minus := finite (p-e) (by simp [e,nz])
      have eq := splitForm_parallelogram (M p) (M e)
      rw [map_add] at plus
      rw [map_sub] at minus
      rw [plus,minus,show splitForm (M e)=0 from zero 0] at eq
      linarith
    · exact finite p nz
  have absurd := all (M.symm (xyz 0 0 1,1))
  simpa [splitForm] using absurd

/-- The required nonzero polynomial of degree at most two in ordinary
affine coordinates, for every transformed split quadric. -/
theorem exists_affineQuadratic_of_splitForm (M : Transformation) :
    ∃ c : Fin 10 → ℝ, c≠0 ∧ ∀ x, affineQuadratic c x=splitForm (M (x,1)) := by
  let row := fun i => affineCoordinates ((coordMap i).comp M.toLinearMap)
  let weight := affineCoordinates ((LinearMap.snd ℝ (Space 3) ℝ).comp M.toLinearMap)
  let P := productCoefficients weight (row 2)
  let Q := productCoefficients (row 0) (row 1)
  have eval (x : Space 3) : affineQuadratic (P-Q) x=splitForm (M (x,1)) := by
    have lin : affineQuadratic (P-Q) x = affineQuadratic P x-affineQuadratic Q x := by
      dsimp only [affineQuadratic,Pi.sub_apply]
      ring
    rw [lin,show affineQuadratic P x = _ from productCoefficients_eval _ _ _,show affineQuadratic Q x = _ from productCoefficients_eval _ _ _]
    simp only [row,weight,affineCoordinates_eval,LinearMap.comp_apply,LinearMap.snd_apply,LinearEquiv.coe_coe]
    rfl
  refine ⟨P-Q,?_,eval⟩
  obtain ⟨x,hx⟩ := splitForm_nonzero_on_affine_chart M
  intro eq
  exact hx ((eval x).symm.trans (by rw [eq]; simp [affineQuadratic]))

end AFEquality.RuledQuadric
