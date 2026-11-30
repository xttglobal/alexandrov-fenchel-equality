/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.TouchingSpan
import AFEquality.CriticalCollections
import AFEquality.Auxiliary
import AFEquality.FacetChart
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-! The rank criterion for extreme directions of polytopes in terms of the exposed faces. -/

noncomputable section
namespace AFEquality

open Set Filter
open scoped RealInnerProductSpace Pointwise

variable {n m : ℕ}

/-- On a polytope, any functional constant on an exposed face can be added to a sufficiently
large multiple of the exposing functional while preserving all maximizers of the original face. -/
private theorem eventually_normal_add {K : Body n} (hp : IsPolytope K) (u w : Space n)
    (hw : w ∈ (vectorSpan ℝ (exposedFace K u))ᗮ) :
    ∀ᶠ t : ℝ in atTop, t • u + w ∈ faceNormalCone K u := by
  obtain ⟨V,hV,hK⟩ := hp
  obtain ⟨x,hx⟩ := exposedFace_nonempty K u
  have constant {y : Space n} (hy : y ∈ exposedFace K u) : ⟪w,y⟫ = ⟪w,x⟫ := by
    have e := Submodule.inner_left_of_mem_orthogonal (vsub_mem_vectorSpan ℝ hy hx) hw
    change ⟪w,y-x⟫ = 0 at e
    rwa [inner_sub_right,sub_eq_zero] at e
  have bound : ∀ᶠ t : ℝ in atTop, ∀ y ∈ V, ⟪t • u+w,y⟫ ≤ ⟪t • u+w,x⟫ := by
    apply (eventually_all_finite hV).2
    intro y hy
    have hyK : y ∈ (K : Set (Space n)) := by
      rw [hK]
      exact subset_convexHull ℝ V hy
    have hle : ⟪u,y⟫ ≤ h K u := le_support K (innerSL ℝ u) hyK
    rcases hle.eq_or_lt with e | e
    · exact .of_forall fun t => by
        simp only [inner_add_left,real_inner_smul_left,e,hx.2,constant ⟨hyK,e⟩,le_refl]
    · have gap : 0 < h K u-⟪u,y⟫ := sub_pos.mpr e
      filter_upwards [eventually_ge_atTop ((⟪w,y⟫-⟪w,x⟫)/(h K u-⟪u,y⟫))] with t ht
      have ht' := (div_le_iff₀ gap).mp ht
      simp only [inner_add_left,real_inner_smul_left,hx.2]
      linarith only [ht']
  filter_upwards [bound] with t ht
  rw [mem_faceNormalCone_iff]
  intro a ha y hy
  have hyV : y ∈ convexHull ℝ V := by rw [← hK]; exact hy
  have hxy : ⟪t • u+w,y⟫ ≤ ⟪t • u+w,x⟫ :=
    convexHull_min ht (convex_halfSpace_le (innerSL ℝ (t • u+w)).toLinearMap.isLinear _) hyV
  simpa only [inner_add_left,real_inner_smul_left,hx.2,ha.2,constant ha] using hxy

theorem normal_orthogonal_exposedFace (K : Body n) (u : Space n) {w : Space n}
    (hw : w ∈ faceNormalCone K u) : w ∈ (vectorSpan ℝ (exposedFace K u))ᗮ := by
  obtain ⟨x,hx⟩ := exposedFace_nonempty K u
  have hle : vectorSpan ℝ (exposedFace K u) ≤ (innerSL ℝ w).ker := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hx]
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    change ⟪w,y-x⟫ = 0
    rw [inner_sub_right,(hw hx).2,(hw hy).2,sub_self]
  exact ((vectorSpan ℝ (exposedFace K u)).mem_orthogonal' w).mpr fun _ hv => hle hv

/-- The rank bound from exposed faces is sufficient for extremality for every convex body. -/
theorem exposedFace_span_le_touching_orthogonal (K : Body n) (u : Space n) :
    vectorSpan ℝ (exposedFace K u) ≤ (Submodule.span ℝ (touchingCone K u))ᗮ := by
  have hle : Submodule.span ℝ (touchingCone K u) ≤ (vectorSpan ℝ (exposedFace K u))ᗮ :=
    Submodule.span_le.mpr fun _ hw => normal_orthogonal_exposedFace K u (touchingCone_subset_normalCone K u hw)
  simpa using Submodule.orthogonal_le hle

/-- For polytopes, the direction space of the exposed face is exactly the perpendicular
space of the touching cone. No full-dimensionality or interior-point condition is needed. -/
theorem touching_orthogonal_eq_face_span {K : Body n} (hp : IsPolytope K) (u : Space n) :
    (Submodule.span ℝ (touchingCone K u))ᗮ = vectorSpan ℝ (exposedFace K u) := by
  apply le_antisymm _ (exposedFace_span_le_touching_orthogonal K u)
  have sub : (vectorSpan ℝ (exposedFace K u))ᗮ ≤ Submodule.span ℝ (touchingCone K u) := by
    intro w hw
    obtain ⟨t,ht,hplus,hminus⟩ := ((eventually_ge_atTop (0:ℝ)).and
      ((eventually_normal_add hp u w hw).and
        (eventually_normal_add hp u (-w) ((vectorSpan ℝ (exposedFace K u))ᗮ.neg_mem hw)))).exists
    exact (mem_span_touchingCone_iff K u w).mpr ⟨t,ht,hplus,by simpa only [sub_eq_add_neg] using hminus⟩
  simpa using Submodule.orthogonal_le sub

theorem vectorSpan_minkowski (K L : Body n) :
    vectorSpan ℝ ((K+L : Body n) : Set (Space n)) =
      vectorSpan ℝ (K : Set (Space n)) ⊔ vectorSpan ℝ (L : Set (Space n)) := by
  obtain ⟨a,ha⟩ := K.nonempty
  obtain ⟨b,hb⟩ := L.nonempty
  have hab : a+b ∈ K+L := Set.add_mem_add ha hb
  rw [vectorSpan_eq_span_vsub_set_right ℝ hab]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
    exact Submodule.mem_sup.mpr ⟨x-a,vsub_mem_vectorSpan ℝ hx ha,y-b,
      vsub_mem_vectorSpan ℝ hy hb,by change (x-a)+(y-b) = x+y-(a+b); abel⟩
  · apply sup_le
    · rw [vectorSpan_eq_span_vsub_set_right ℝ ha]
      apply Submodule.span_mono
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨x+b,Set.add_mem_add hx hb,by change (x+b)-(a+b)=x-a; abel⟩
    · rw [vectorSpan_eq_span_vsub_set_right ℝ hb]
      apply Submodule.span_mono
      rintro _ ⟨y,hy,rfl⟩
      exact ⟨a+y,Set.add_mem_add ha hy,by change (a+y)-(a+b)=y-b; abel⟩

theorem collectionSpan_eq_sum_direction (C : Fin m → Body n) (I : Finset (Fin m)) :
    collectionSpan C I = vectorSpan ℝ ((∑ i ∈ I, C i : Body n) : Set (Space n)) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    change (Finset.sup ∅ _) = _
    simp only [Finset.sup_empty,Finset.sum_empty]
    exact (vectorSpan_singleton ℝ (0 : Space n)).symm
  | insert i I hi ih =>
    unfold collectionSpan at ih ⊢
    rw [Finset.sup_insert,Finset.sum_insert hi,vectorSpan_minkowski,ih,direction_affineSpan]

theorem projectedFace_finrank (K : Body (m+1)) (u : Sphere (m+1)) :
    Module.finrank ℝ (vectorSpan ℝ (projectedFace K u : Set (Space m))) =
      Module.finrank ℝ (vectorSpan ℝ (exposedFace K u.val)) := by
  let S := vectorSpan ℝ (exposedFace K u.val)
  let T := tangentCoordinates u
  let f := T.comp S.subtype
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have ort := normal_orthogonal_exposedFace K u.val (w := u.val) (Subset.rfl : exposedFace K u.val ⊆ _)
    have hi := tangentCoordinates_inner u x.val x.val
    have hzero : tangentCoordinates u x.val = 0 := hx
    rw [hzero,inner_zero_left,Submodule.inner_left_of_mem_orthogonal x.property ort,zero_mul,sub_zero] at hi
    exact Subtype.ext (inner_self_eq_zero.mp hi.symm)
  have he : LinearMap.range f = S.map T := by simp [f,LinearMap.range_comp]
  have ht : S.map T = vectorSpan ℝ (projectedFace K u : Set (Space m)) := by
    rw [coe_projectedFace_eq_image_tangentCoordinates]
    exact T.toAffineMap.map_vectorSpan
  rw [← ht,← he]
  exact (LinearEquiv.ofInjective f inj).finrank_eq.symm

theorem projected_collection_rank (C : Fin m → Body (n+1)) (I : Finset (Fin m)) (u : Sphere (n+1)) :
    collectionRank (fun i => projectedFace (C i) u) I =
      Module.finrank ℝ (vectorSpan ℝ (exposedFace (∑ i ∈ I, C i) u.val)) := by
  rw [collectionRank,collectionSpan_eq_sum_direction,← projectedFace_sum,projectedFace_finrank]

theorem extremeDirections_polytopes_iff (C : Fin m → Body (n+1)) (hc : ∀ i, IsPolytope (C i))
    (u : Sphere (n+1)) : u ∈ extremeDirections C ↔ EssentialCollection (fun i => projectedFace (C i) u) := by
  have hp (I : Finset (Fin m)) : IsPolytope (∑ i ∈ I, C i) := by
    induction I using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨{0},finite_singleton _,(convexHull_singleton (𝕜 := ℝ) (0 : Space (n+1))).symm⟩
    | insert i I hi ih => rw [Finset.sum_insert hi]; exact (hc i).add ih
  constructor
  · intro hu I
    rcases I.eq_empty_or_nonempty with rfl | hi
    · simp
    rw [projected_collection_rank,← touching_orthogonal_eq_face_span (hp I)]
    exact hu I hi
  · intro hu I _
    rw [touching_orthogonal_eq_face_span (hp I),← projected_collection_rank]
    exact hu I

end AFEquality
