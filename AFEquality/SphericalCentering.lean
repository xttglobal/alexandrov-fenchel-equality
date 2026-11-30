/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BlockProjectionSpace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! The continuous centering operator subtracting the spherical L² projection onto linear forms. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {n : ℕ}

def sphereLinear (n : ℕ) : Space n →L[ℝ] C(Sphere n,ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => ⟨fun u => ⟪u.val,x⟫,continuous_subtype_val.inner continuous_const⟩
    map_add' := fun x y => ContinuousMap.ext fun u => inner_add_right u.val x y
    map_smul' := fun r x => ContinuousMap.ext fun u => real_inner_smul_right u.val x r }

theorem sphereLinear_injective : Function.Injective (sphereLinear n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra nz
  let u := unitDirection x nz
  have h := congrArg (fun f : C(Sphere n,ℝ) => f u) hx
  change ⟪(NormedSpace.normalize x),x⟫ = 0 at h
  have a := congrArg (fun z : Space n => ⟪z,x⟫) (NormedSpace.norm_smul_normalize x)
  change ⟪‖x‖ • NormedSpace.normalize x,x⟫ = ⟪x,x⟫ at a
  rw [real_inner_smul_left,h,mul_zero] at a
  exact nz (inner_self_eq_zero.mp a.symm)

abbrev sphereLebesgue (n : ℕ) : Measure (Sphere n) := (volume : Measure (Space n)).toSphere

private def linearToL2 (n : ℕ) : Space n →L[ℝ] Lp ℝ 2 (sphereLebesgue n) :=
  (ContinuousMap.toLp 2 (sphereLebesgue n) ℝ).comp (sphereLinear n)

private theorem linearToL2_injective : Function.Injective (linearToL2 n) :=
  (ContinuousMap.toLp_injective (sphereLebesgue n)).comp sphereLinear_injective

private abbrev linearRange (n : ℕ) := LinearMap.range (linearToL2 n).toLinearMap

private def linearL2Equiv (n : ℕ) : Space n ≃L[ℝ] linearRange n :=
  (LinearEquiv.ofInjective (linearToL2 n).toLinearMap linearToL2_injective).toContinuousLinearEquiv

/-- Coefficients of the orthogonal projection in spherical L² onto restrictions of linear forms. -/
def centeringVector (n : ℕ) : C(Sphere n,ℝ) →L[ℝ] Space n :=
  (linearL2Equiv n).symm.toContinuousLinearMap.comp
    ((linearRange n).orthogonalProjectionOnto.comp (ContinuousMap.toLp 2 (sphereLebesgue n) ℝ))

/-- The supremum-norm continuous normalization used for the block projections. -/
def sphereCenter (n : ℕ) : C(Sphere n,ℝ) →L[ℝ] C(Sphere n,ℝ) :=
  ContinuousLinearMap.id ℝ _ - (sphereLinear n).comp (centeringVector n)

theorem centeringVector_linear (v : Space n) : centeringVector n (sphereLinear n v) = v := by
  let z := linearL2Equiv n v
  change (linearL2Equiv n).symm ((linearRange n).orthogonalProjectionOnto (z : Lp ℝ 2 (sphereLebesgue n))) = v
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact (linearL2Equiv n).symm_apply_apply _

theorem sphereCenter_linear (v : Space n) : sphereCenter n (sphereLinear n v) = 0 := by
  change sphereLinear n v - sphereLinear n (centeringVector n (sphereLinear n v)) = 0
  rw [centeringVector_linear,sub_self]

theorem sphereCenter_eq_of_class_eq {m : ℕ} (p q : differenceSpace (m+2))
    (eq : (LinearMap.ker (shapeTests (m+1))).mkQ p = (LinearMap.ker (shapeTests (m+1))).mkQ q) :
    sphereCenter (m+2) p.val = sphereCenter (m+2) q.val := by
  have null : p-q ∈ LinearMap.ker (shapeTests (m+1)) := (Submodule.Quotient.eq _).mp eq
  obtain ⟨v,lin⟩ := (kernel_shapeTests (p-q)).mp null
  have e : p.val-q.val = sphereLinear (m+2) v := ContinuousMap.ext lin
  apply sub_eq_zero.mp
  rw [← map_sub,e,sphereCenter_linear]

end AFEquality.SubspaceProduct
