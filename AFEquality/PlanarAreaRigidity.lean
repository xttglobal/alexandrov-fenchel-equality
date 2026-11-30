/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChartNormalRigidity
import AFEquality.PrescribedFacetNormals

noncomputable section
namespace AFEquality.FacetMatrix
open Set MeasureTheory Matrix
open scoped Pointwise RealInnerProductSpace Matrix

/-- Minkowski uniqueness for arbitrary compact convex sets in the plane,
including lower-dimensional sets. -/
theorem planar_translate_of_equal_pairings (P Q : Body 2) (C : Fin 0 → Body 2)
    (null : ∀ T, afVolume T P C = afVolume T Q C) : ∃ z, P = Q+pointBody z := by
  classical
  let f := fun u : Sphere 2 => h P u.val - h Q u.val
  have linear_on (s : Finset (Sphere 2)) : ∃ z : Space 2, ∀ u ∈ s, f u = ⟪u.val,z⟫ := by
    obtain ⟨ι,ft,de,A,has⟩ := exists_chart_with_normals s
    obtain ⟨z,atNormal⟩ := A.translates_on_chart_normals C (fun j => j.elim0) P Q null
    refine ⟨z,fun u hu => ?_⟩
    obtain ⟨j,rfl⟩ := has u hu
    exact atNormal j
  obtain ⟨ι,ft,de,A,_⟩ := exists_chart_with_normals (n:=1) ∅
  let s := Finset.univ.image A.normal
  obtain ⟨z,hz⟩ := linear_on s
  have every (u : Sphere 2) : f u = ⟪u.val,z⟫ := by
    obtain ⟨y,hy⟩ := linear_on (insert u s)
    have eq : y = z := by
      apply A.translations_injective
      funext j
      have mem : A.normal j ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      exact (hy _ (Finset.mem_insert_of_mem mem)).symm.trans (hz _ mem)
    exact eq ▸ hy u (Finset.mem_insert_self u s)
  have on (u : Sphere 2) : h P u.val = h (Q+pointBody z) u.val := by
    rw [h_add,h_point]
    have value := every u
    dsimp only [f] at value
    linarith
  refine ⟨z,support_injective (funext fun l => ?_)⟩
  let v := (InnerProductSpace.toDual ℝ (Space 2)).symm l
  have vl : innerSL ℝ v = l := ContinuousLinearMap.ext fun y => InnerProductSpace.toDual_symm_apply (x:=y) (y:=l)
  rw [← vl]
  change h P v = h (Q+pointBody z) v
  by_cases eq : v = 0
  · rw [eq]
    have atZero (K : Body 2) : h K (0 : Space 2) = 0 := by
      simpa using h_smul_normal K (0 : Space 2) (c:=0) le_rfl
    rw [atZero,atZero]
  · have np : 0 < ‖v‖ := norm_pos_iff.mpr eq
    let u : Sphere 2 := ⟨‖v‖⁻¹ • v,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr np),inv_mul_cancel₀ np.ne'])⟩
    have repr : ‖v‖ • u.val = v := by
      change ‖v‖ • ‖v‖⁻¹ • v = v
      rw [smul_smul,mul_inv_cancel₀ np.ne',one_smul]
    calc h P v = ‖v‖ * h P u.val := (congrArg (h P) repr.symm).trans (h_smul_normal P u.val np.le)
         _ = ‖v‖ * h (Q+pointBody z) u.val := congrArg _ (on u)
         _ = h (Q+pointBody z) v := (h_smul_normal _ u.val np.le).symm.trans (congrArg (h _) repr)

/-- Equality of planar surface area measures characterizes translates. -/
theorem planar_area_eq_iff_translate (P Q : Body 2) (C : Fin 0 → Body 2) :
    (mixedAreaMeasure (Fin.cons P C)).toMeasure = (mixedAreaMeasure (Fin.cons Q C)).toMeasure ↔
      ∃ z, P = Q+pointBody z := by
  rw [SimpleFacetChart.area_eq_iff_pairings]
  exact ⟨planar_translate_of_equal_pairings P Q C, fun ⟨z,e⟩ T => e ▸ afVolume_translate_right T Q C z⟩

end AFEquality.FacetMatrix
