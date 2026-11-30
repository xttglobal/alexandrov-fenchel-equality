/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FacetTranslationGluing
import AFEquality.LineMeasure

noncomputable section
namespace AFEquality.FacetMatrix
open Set
open scoped RealInnerProductSpace Pointwise Matrix

/-- Two compact convex sets in a line have the same length exactly when one
is a translate of the other. This includes singletons. -/
theorem line_translate_of_equal_volume (P Q : Body 1) (eq : bodyVolume P = bodyVolume Q) :
    ∃ z : Space 1, P = Q + pointBody z := by
  let e := positivePole.val
  let d := h P e - h Q e
  let z := d • e
  have ep : e = EuclideanSpace.single 0 (1 : ℝ) := rfl
  have en : negativePole.val = -e := by
    change EuclideanSpace.single 0 (-1 : ℝ) = -EuclideanSpace.single 0 1
    ext i
    obtain rfl := Subsingleton.elim i 0
    simp
  have unit : ⟪e,e⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq,show ‖e‖ = 1 from mem_sphere_zero_iff_norm.mp positivePole.property]
    norm_num
  have vp : h P e = h (Q + pointBody z) e := by
    rw [h_add,h_point,show ⟪e,z⟫ = d by simp only [z,real_inner_smul_right,unit,mul_one]]
    dsimp only [d]
    ring
  have vn : h P (-e) = h (Q + pointBody z) (-e) := by
    rw [bodyVolume_line,bodyVolume_line] at eq
    change h P e + h P negativePole.val = h Q e + h Q negativePole.val at eq
    rw [en] at eq
    rw [h_add,h_point,inner_neg_left,show ⟪e,z⟫ = d by simp only [z,real_inner_smul_right,unit,mul_one]]
    dsimp only [d]
    linarith
  refine ⟨z,support_injective (funext fun f => ?_)⟩
  let v := (InnerProductSpace.toDual ℝ (Space 1)).symm f
  have vf : innerSL ℝ v = f := ContinuousLinearMap.ext fun y => InnerProductSpace.toDual_symm_apply (x:=y) (y:=f)
  rw [← vf]
  change h P v = h (Q+pointBody z) v
  have expand : v = (v 0) • e := by
    ext i
    obtain rfl := Subsingleton.elim i 0
    simp [ep]
  by_cases pos : 0 ≤ v 0
  · conv_lhs => rw [expand,h_smul_normal _ _ pos,vp]
    rw [← h_smul_normal _ _ pos,← expand]
  · have neg : 0 ≤ -(v 0) := neg_nonneg.mpr (le_of_not_ge pos)
    have expand' : v = -(v 0) • (-e) := by simpa using expand
    conv_lhs => rw [expand',h_smul_normal _ _ neg,vn]
    rw [← h_smul_normal _ _ neg,← expand']

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The mixed-area kernel on a common planar simple fan consists of translations. -/
theorem SimpleFacetChart.planar_translate (A : SimpleFacetChart 2 ι) (P Q : Body 2)
    (C : Fin 0 → Body 2) (pP : IsPolytope P) (pQ : IsPolytope Q)
    (rP : faceRefines A.body P) (rQ : faceRefines A.body Q)
    (null : ∀ T, afVolume T P C = afVolume T Q C) : ∃ z, P = Q + pointBody z := by
  classical
  let v := fun (L : Body 2) (i : ι) => bodyVolume (projectedFace L (A.normal i))
  have form (L T : Body 2) (poly : IsPolytope L) (ref : faceRefines A.body L) :
      (∑ i, A.heights T i * v L i) = 2*afVolume T L C := by
    let D : Fin 1 → Body 2 := Fin.cons L C
    have same (j : Fin 1) : D j = L := by
      obtain rfl := Subsingleton.elim j 0
      rfl
    have formula := mixedVolume_on_support_chart (m:=0) A.body A.normal (A.heights A.body)
      A.present A.centered A.injective (fun x hx => (A.simple x hx).1) D
      (fun j => same j ▸ poly) (fun j => same j ▸ ref) T
    simp_rw [same,mixedVolume_self] at formula
    exact_mod_cast formula
  have sig : (fun i => v P i - v Q i) = 0 :=
    A.dot_heights_separate (Classical.choice A.exists_basis) _ (fun T => by
      change ∑ i, A.heights T i * (v P i-v Q i) = 0
      simp only [mul_sub,Finset.sum_sub_distrib,form P T pP rP,form Q T pQ rQ,null T,sub_self])
  apply A.translate_of_projected_translates P Q rP rQ
  intro i
  exact line_translate_of_equal_volume _ _ (sub_eq_zero.mp (congrFun sig i))

end AFEquality.FacetMatrix
