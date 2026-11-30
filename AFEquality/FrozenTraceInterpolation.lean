/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FiniteBlockInterpolation
import AFEquality.IntrinsicLift

/-! Finite interpolation of intrinsic support differences, with exact reproduction of linear forms. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {n : ℕ}

/-- The difference of point supports for a translation vector. -/
def translationDifference (n : ℕ) : Space n →ₗ[ℝ] differenceSpace n where
  toFun v := asDifference (pointBody v) 0
  map_add' v w := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro u
    change h (pointBody (v+w)) u.val - h 0 u.val = _ + _
    simp [asDifference, sphereSupport, h_point, h_zero, inner_add_right]
  map_smul' r v := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro u
    change h (pointBody (r • v)) u.val - h 0 u.val = r • _
    simp [asDifference, sphereSupport, h_point, h_zero, real_inner_smul_right]

@[simp] theorem translationDifference_apply (v : Space n) (z : Sphere n) :
    (translationDifference n v).val z = ⟪z.val,v⟫ := by
  change h (pointBody v) z.val - h 0 z.val = _
  rw [h_point, h_zero, sub_zero]

theorem intrinsicLift_translation (S : Submodule ℝ (Space n)) {d : ℕ}
    (s : Module.finrank ℝ S = d) (v : Space d) :
    intrinsicLift S s (translationDifference d v) = translationDifference n (includeCoordinates S s v) := by
  change intrinsicLift S s (asDifference (pointBody v) 0) = _
  rw [intrinsicLift_difference]
  apply Subtype.ext
  apply ContinuousMap.ext
  intro u
  change h (includeBody S s (pointBody v)) u.val - h (includeBody S s 0) u.val = _
  rw [h_includeBody, h_includeBody, h_point, h_zero, sub_zero, translationDifference_apply]
  exact (real_inner_comm ..).trans ((inner_include S s v u.val).symm.trans (real_inner_comm ..))

theorem eq_zero_of_inner_zero_on_spanning {Z : Set (Sphere n)}
    (spans : Submodule.span ℝ (Subtype.val '' Z) = ⊤) (v : Space n)
    (vanishes : ∀ z ∈ Z, ⟪z.val,v⟫ = 0) : v = 0 := by
  have incl : Submodule.span ℝ (Subtype.val '' Z) ≤ (innerSL ℝ v).toLinearMap.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    exact (real_inner_comm ..).trans (vanishes z hz)
  rw [spans] at incl
  have self : ⟪v,v⟫ = 0 := incl (Submodule.mem_top (R := ℝ) (x := v))
  exact inner_self_eq_zero.mp self

def intrinsicRestriction (Z : Set (Sphere n)) : differenceSpace n →ₗ[ℝ] (Z → ℝ) :=
  LinearMap.pi fun z => ((ContinuousMap.evalCLM ℝ z.val).toLinearMap).comp (differenceSpace n).subtype

/-- Restriction to a finite spanning set has a finite-dimensional section in 𝒟 which
contains the translations. -/
theorem exists_intrinsic_interpolation (Z : Set (Sphere (n+1))) (fin : Z.Finite)
    (spans : Submodule.span ℝ (Subtype.val '' Z) = ⊤) :
    ∃ S : Submodule ℝ (differenceSpace (n+1)), FiniteDimensional ℝ S ∧
      (LinearMap.range (translationDifference (n+1)) ≤ S) ∧
      Function.Bijective ((intrinsicRestriction Z).domRestrict S) := by
  classical
  let R := intrinsicRestriction Z
  have dis : Disjoint (LinearMap.range (translationDifference (n+1))) R.ker := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨v,rfl⟩ hv
    have zero := LinearMap.mem_ker.mp hv
    have zv : v = 0 := eq_zero_of_inner_zero_on_spanning spans v fun z hz => by
      simpa only [← translationDifference_apply] using
        (show (translationDifference _ v).val z = 0 from congrFun zero ⟨z,hz⟩)
    rw [zv, map_zero]
  obtain ⟨S,contains,compl⟩ := dis.exists_isCompl
  have inj := LinearMap.injective_domRestrict_iff.mpr compl.disjoint
  letI := fin.fintype
  refine ⟨S,FiniteDimensional.of_injective (R.domRestrict S) inj,contains,inj,?_⟩
  intro f
  let f' (u : Sphere (n+1)) := if hu : u ∈ Z then f ⟨u,hu⟩ else 0
  obtain ⟨P,Q,_,_,values⟩ := interpolate_finite_support_values fin.toFinset f'
  obtain ⟨a,b,ha,hb,sum⟩ := Submodule.codisjoint_iff_exists_add_eq.mp compl.codisjoint (asDifference P Q)
  have eq := congrArg R sum
  rw [map_add,LinearMap.mem_ker.mp hb,add_zero] at eq
  refine ⟨⟨a,ha⟩,eq.trans ?_⟩
  funext z
  change sphereSupport P z.val - sphereSupport Q z.val = f z
  simpa [f', z.property] using values z.val (fin.mem_toFinset.mpr z.property)

end AFEquality.SubspaceProduct
