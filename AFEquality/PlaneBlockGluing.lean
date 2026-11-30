/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MaximalBlockSupport
import AFEquality.CriticalProjectedNullity
import AFEquality.PlanarAreaRigidity
import AFEquality.EquatorialSupports
import AFEquality.HomogeneousAtoms

/-! Gluing the planar slices of a single deficient three-dimensional
reference. The linear algebra of the gluing is dimension-independent. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory FacetMatrix FacetMatrix.SimpleFacetChart
open scoped RealInnerProductSpace
variable {n r : ℕ}

theorem h_project_to_subspace (S : Submodule ℝ (Space n)) (d : Module.finrank ℝ S = r)
    (P : Body n) (x : Space n) :
    h (includeBody S d (orthogonalBody S d P)) x = h P (S.starProjection x) := by
  rw [h_includeBody]
  change sSup ((innerSL ℝ (orthogonalCoordinates S d x)) '' ((orthogonalCoordinates S d) '' (P : Set _))) = _
  rw [image_image]
  apply congrArg sSup (image_congr fun y _ => ?_)
  change ⟪orthogonalCoordinates S d x,orthogonalCoordinates S d y⟫ = ⟪S.starProjection x,y⟫
  rw [← inner_include]
  let b := ((stdOrthonormalBasis ℝ S).reindex (finCongr d)).repr
  exact congrArg (fun v : S => inner ℝ (v : Space n) y) (b.symm_apply_apply (S.orthogonalProjectionOnto x))

private theorem unit_normal_in_subspace (S : Submodule ℝ (Space n)) (dim : 2 ≤ Module.finrank ℝ S)
    (x : Space n) : ∃ u : Sphere n, u.val ∈ S ∧ ⟪u.val,x⟫ = 0 := by
  let L := (innerSL ℝ x).toLinearMap.comp S.subtype
  have rank := L.finrank_range_add_finrank_ker
  have small := L.range.finrank_le
  rw [Module.finrank_self] at small
  have positive : 0 < Module.finrank ℝ L.ker := by omega
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp positive
  have ne : (v.val : Space n) ≠ 0 := fun eq => hv (Subtype.ext (Subtype.ext eq))
  let u := unitDirection (v.val : Space n) ne
  refine ⟨u,S.smul_mem _ v.val.property,?_⟩
  have null : ⟪x,(v.val : Space n)⟫ = 0 := (LinearMap.mem_ker.mp v.property)
  change ⟪‖(v.val : Space n)‖⁻¹ • (v.val : Space n), x⟫ = 0
  rw [real_inner_smul_left,show ⟪(v.val : Space n),x⟫ = 0 from (real_inner_comm x _).trans null,mul_zero]

set_option maxHeartbeats 1500000 in
private theorem h_add_orthogonal (S : Submodule ℝ (Space n)) (H : Body n)
    (inside : (affineSpan ℝ (H : Set (Space n))).direction ≤ S) {a : Space n} (ha : a ∈ H)
    (x y : Space n) (hy : y ∈ Sᗮ) : h H (x+y) = h H x+⟪y,a⟫ := by
  have t {z} (hz : z ∈ H) : ⟪y,z⟫ = ⟪y,a⟫ := by
    apply sub_eq_zero.mp
    rw [← inner_sub_right]
    apply Submodule.inner_left_of_mem_orthogonal (K:=S) _ hy
    apply inside
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ (s:=(H : Set (Space n))) hz ha
  obtain ⟨z,hz,eq⟩ := support_attained H (innerSL ℝ (x+y))
  obtain ⟨b,hb,eb⟩ := support_attained H (innerSL ℝ x)
  have ub := le_support H (innerSL ℝ x) hz
  have lb := le_support H (innerSL ℝ (x+y)) hb
  change ⟪x+y,z⟫ = h H (x+y) at eq
  change ⟪x,b⟫ = h H x at eb
  change ⟪x,z⟫ ≤ h H x at ub
  change ⟪x+y,b⟫ ≤ h H (x+y) at lb
  rw [inner_add_left,t hz] at eq
  rw [inner_add_left,t hb,eb] at lb
  linarith

/-- Slice proportionality on every equator through the complementary space
forces the part away from the block's orthogonal projection to be linear. -/
theorem glue_full_block_slices (S : Submodule ℝ (Space n)) (dim : 2 ≤ Module.finrank ℝ S)
    (d : Module.finrank ℝ S = r) (X Y H : Body n)
    (inside : (affineSpan ℝ (H : Set (Space n))).direction ≤ S)
    (slices : ∀ u : Sphere n, u.val ∈ S → ∃ (a : ℝ) (w : Space n), ∀ z : Space n, ⟪u.val,z⟫ = 0 →
      h X z - h Y z = a*h H z + ⟪z,w⟫) :
    ∃ v : Space n, ∀ z : Space n, h X z-h Y z = ⟪z,v⟫ +
      (h (includeBody S d (orthogonalBody S d X)) z - h (includeBody S d (orthogonalBody S d Y)) z) := by
  obtain ⟨a,ha⟩ := H.nonempty
  obtain ⟨u₀,hu₀,_⟩ := unit_normal_in_subspace S dim 0
  obtain ⟨t₀,w₀,s₀⟩ := slices u₀ hu₀
  let w := w₀+t₀ • a
  have inner0 {z : Space n} (hz : z ∈ Sᗮ) {u : Space n} (hu : u ∈ S) : ⟪u,z⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal hu hz
  have hzero (P : Body n) : h P 0 = 0 := by simpa using h_smul_normal P (0 : Space n) (c:=0) le_rfl
  have val {y : Space n} (hy : y ∈ Sᗮ) : h X y-h Y y = ⟪y,w⟫ := by
    have on := s₀ y (inner0 hy hu₀)
    have supp := h_add_orthogonal S H inside ha 0 y hy
    rw [zero_add,hzero,zero_add] at supp
    rw [supp] at on
    rw [on,inner_add_right,real_inner_smul_right,add_comm]
  refine ⟨w-S.starProjection w,fun z => ?_⟩
  let x := S.starProjection z
  let y := z-x
  have hy : y ∈ Sᗮ := S.sub_starProjection_mem_orthogonal z
  have xy : x+y = z := by dsimp only [y]; abel
  obtain ⟨u,hu,hux⟩ := unit_normal_in_subspace S dim x
  obtain ⟨t,q,eq⟩ := slices u hu
  have e1 := eq (x+y) (by rw [inner_add_right,hux,inner0 hy hu,add_zero])
  have e2 := eq x hux
  have e3 := eq y (inner0 hy hu)
  have hs := h_add_orthogonal S H inside ha 0 y hy
  rw [zero_add,hzero,zero_add] at hs
  rw [h_add_orthogonal S H inside ha x y hy,inner_add_left,xy] at e1
  rw [hs] at e3
  rw [h_project_to_subspace,h_project_to_subspace,inner_sub_right,← S.inner_starProjection_left_eq_right]
  have v := val hy
  rw [inner_sub_left] at v
  change h X z-h Y z = ⟪z,w⟫-⟪x,w⟫+(h X x-h Y x)
  linarith only [e1,e2,e3,v]

end AFEquality.SubspaceProduct
