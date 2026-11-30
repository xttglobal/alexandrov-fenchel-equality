/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledQuadricProjective
import Mathlib.LinearAlgebra.Projection

/-! Projective incidence for three skew lines. Their homogeneous planes become
the two coordinate planes and the diagonal. A projective line meeting all
three is the product of one fixed one-dimensional subspace with itself. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Set Module Submodule

/-- The homogeneous normal form of three pairwise complementary planes. -/
def skewFrame (U V W : Submodule ℝ Homogeneous) (uv : IsCompl U V)
    (uw : IsCompl U W) (vw : IsCompl V W) : Homogeneous ≃ₗ[ℝ] W × W :=
  LinearMap.equivProdOfSurjectiveOfIsCompl (W.projectionOnto V vw.symm)
    (W.projectionOnto U uw.symm) (range_projectionOnto _) (range_projectionOnto _)
    (by simpa only [ker_projectionOnto] using uv.symm)

section Frame
variable {U V W : Submodule ℝ Homogeneous} (uv : IsCompl U V) (uw : IsCompl U W) (vw : IsCompl V W)

theorem skewFrame_left {x : Homogeneous} :
    (skewFrame U V W uv uw vw x).2 = 0 ↔ x ∈ U := projectionOnto_apply_eq_zero_iff uw.symm

theorem skewFrame_right {x : Homogeneous} :
    (skewFrame U V W uv uw vw x).1 = 0 ↔ x ∈ V := projectionOnto_apply_eq_zero_iff vw.symm

theorem skewFrame_diagonal (x : W) : skewFrame U V W uv uw vw x = (x,x) :=
  Prod.ext (projectionOnto_apply_left _ _) (projectionOnto_apply_left _ _)

end Frame

private def prodParts {E : Type*} [AddCommGroup E] [Module ℝ E] (A B : Submodule ℝ E) :
    A.prod B ≃ₗ[ℝ] A × B where
  toFun x := (⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩)
  invFun p := ⟨(p.1.val,p.2.val),p.1.property,p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- In the standard frame a transversal is a product of two identical lines. -/
theorem transversal_product {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (P : Submodule ℝ (E × E)) (dim : finrank ℝ P = 2) {a b c : E}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (left : (a,0) ∈ P)
    (right : (0,b) ∈ P) (diag : (c,c) ∈ P) : P = (ℝ ∙ c).prod (ℝ ∙ c) := by
  let A := ℝ ∙ a
  let B := ℝ ∙ b
  have contained : A.prod B ≤ P := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain ⟨s,rfl⟩ := mem_span_singleton.mp hx
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp hy
    simpa using P.add_mem (P.smul_mem s left) (P.smul_mem t right)
  have dimAB : finrank ℝ (A.prod B) = 2 := by
    rw [(prodParts A B).finrank_eq,finrank_prod,finrank_span_singleton ha,finrank_span_singleton hb]
  have full := eq_of_le_of_finrank_le contained (by rw [dim,dimAB])
  have e : c ∈ A ∧ c ∈ B := by rwa [← full] at diag
  have eqA := eq_of_le_of_finrank_le ((span_singleton_le_iff_mem ..).mpr e.1)
    (by rw [finrank_span_singleton hc,finrank_span_singleton ha])
  have eqB := eq_of_le_of_finrank_le ((span_singleton_le_iff_mem ..).mpr e.2)
    (by rw [finrank_span_singleton hc,finrank_span_singleton hb])
  rw [← full,← eqA,← eqB]

/-- The projective version of the transversal assertion for three skew
lines. The same frame works simultaneously for all the transversals. -/
theorem skew_transversal {U V W : Submodule ℝ Homogeneous}
    (uv : IsCompl U V) (uw : IsCompl U W) (vw : IsCompl V W)
    (P : Submodule ℝ Homogeneous) (dim : finrank ℝ P = 2)
    (hitU : ∃ x ∈ P, x ∈ U ∧ x ≠ 0) (hitV : ∃ x ∈ P, x ∈ V ∧ x ≠ 0)
    (hitW : ∃ x ∈ P, x ∈ W ∧ x ≠ 0) :
    ∃ c : W, c ≠ 0 ∧ P.map (skewFrame U V W uv uw vw).toLinearMap = (ℝ ∙ c).prod (ℝ ∙ c) := by
  let J := skewFrame U V W uv uw vw
  let T := P.map J.toLinearMap
  have rank : finrank ℝ T = 2 := ((equivMapOfInjective _ J.injective P).finrank_eq).symm.trans dim
  obtain ⟨x,xp,xu,xn⟩ := hitU
  obtain ⟨y,yp,yv,yn⟩ := hitV
  obtain ⟨z,zp,zw,zn⟩ := hitW
  let c : W := ⟨z,zw⟩
  have cn : c ≠ 0 := fun h => zn (congrArg Subtype.val h)
  have x0 : (J x).2=0 := (skewFrame_left uv uw vw).mpr xu
  have y0 : (J y).1=0 := (skewFrame_right uv uw vw).mpr yv
  have a : (J x).1 ≠ 0 := fun h => xn (J.map_eq_zero_iff.mp (Prod.ext h x0))
  have b : (J y).2 ≠ 0 := fun h => yn (J.map_eq_zero_iff.mp (Prod.ext y0 h))
  exact ⟨c,cn,transversal_product T rank a b cn ⟨x,xp,Prod.ext rfl x0⟩
    ⟨y,yp,Prod.ext y0 rfl⟩ ⟨z,zp,skewFrame_diagonal uv uw vw c⟩⟩

end AFEquality.RuledQuadric

