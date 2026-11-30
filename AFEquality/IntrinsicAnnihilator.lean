/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SphericalMean
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.InnerProductSpace.Dual

/-! The annihilator of zero first-moment spherical tests consists of linear forms on the support. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {n : ℕ}

theorem weightedMoment_integrable (μ : Measure (Sphere n)) [IsFiniteMeasure μ] (g : C(Sphere n,ℝ)) :
    Integrable (fun u : Sphere n => g u • u.val) μ :=
  (g.continuous.smul continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def weightedMoment (μ : Measure (Sphere n)) [IsFiniteMeasure μ] : C(Sphere n,ℝ) →ₗ[ℝ] Space n where
  toFun g := ∫ u : Sphere n, g u • u.val ∂μ
  map_add' g h := by
    simp only [ContinuousMap.add_apply,add_smul,integral_add (weightedMoment_integrable μ g) (weightedMoment_integrable μ h)]
  map_smul' c g := by
    simp only [ContinuousMap.smul_apply,smul_eq_mul,← smul_smul,integral_smul] <;> rfl

private def weightedTest (μ : Measure (Sphere n)) [IsFiniteMeasure μ] (f : C(Sphere n,ℝ)) :
    C(Sphere n,ℝ) →ₗ[ℝ] ℝ where
  toFun g := ∫ u, f u * g u ∂μ
  map_add' g h := by
    have hi (p : C(Sphere n,ℝ)) : Integrable (fun u => f u * p u) μ :=
      (f.continuous.mul p.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp only [ContinuousMap.add_apply,mul_add,integral_add (hi g) (hi h)]
  map_smul' c g := by
    simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_left_comm (f _) c,integral_const_mul] <;> rfl

/-- A continuous function orthogonal to every continuous weight with zero vector moment
restricts to a linear functional on the support of the measure. -/
theorem linear_on_support_of_zero_moments (μ : Measure (Sphere n)) [IsFiniteMeasure μ]
    (f : C(Sphere n,ℝ)) (annihilates : ∀ g : C(Sphere n,ℝ), weightedMoment μ g = 0 →
      (∫ u, f u*g u ∂μ) = 0) :
    ∃ v : Space n, ∀ u ∈ μ.support, f u = ⟪u.val,v⟫ := by
  let A := weightedMoment μ
  let B := weightedTest μ f
  have ker : LinearMap.ker A ≤ LinearMap.ker B := fun g hg => annihilates g hg
  let F := ((LinearMap.ker A).liftQ B ker).comp A.quotKerEquivRange.symm.toLinearMap
  obtain ⟨L,hL⟩ := F.exists_extend
  have eq (g) : L (A g) = B g := by
    have ev := LinearMap.congr_fun hL (A.rangeRestrict g)
    change L (A g) = (LinearMap.ker A).liftQ B ker (A.quotKerEquivRange.symm ⟨A g,_⟩) at ev
    rw [LinearMap.quotKerEquivRange_symm_apply_image] at ev
    exact ev
  let l := LinearMap.toContinuousLinearMap L
  let v := (InnerProductSpace.toDual ℝ (Space n)).symm l
  let p : C(Sphere n,ℝ) := ⟨fun u => l u.val,l.continuous.comp continuous_subtype_val⟩
  let g := f-p
  have lin : (∫ u, g u * p u ∂μ) = ∫ u, f u * g u ∂μ := by
    have e := l.integral_comp_comm (weightedMoment_integrable μ g)
    simp only [map_smul,smul_eq_mul] at e
    exact e.trans (eq g)
  have hi (φ ψ : C(Sphere n,ℝ)) : Integrable (fun u => φ u * ψ u) μ :=
    (φ.continuous.mul ψ.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : (∫ u, (g u)^2 ∂μ) = 0 := by
    have pt (u : Sphere n) : (g u)^2 = f u*g u - g u*p u := by
      change (f u-p u)^2 = f u*(f u-p u) - (f u-p u)*p u
      ring
    simp_rw [pt]
    rw [integral_sub (hi f g) (hi g p),lin,sub_self]
  have az := (integral_eq_zero_iff_of_nonneg (fun u => sq_nonneg (g u))
    ((g.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp e
  have ae : ∀ᵐ u ∂μ, f u = p u := az.mono fun u hu => by
    have z : g u = 0 := sq_eq_zero_iff.mp hu
    exact sub_eq_zero.mp z
  have sup := Measure.support_subset_of_isClosed (μ:=μ) (isClosed_eq f.continuous p.continuous) ae
  refine ⟨v,fun u hu => (sup hu).trans ?_⟩
  exact (InnerProductSpace.toDual_symm_apply (x:=u.val) (y:=l)).symm.trans (real_inner_comm ..)

end AFEquality
