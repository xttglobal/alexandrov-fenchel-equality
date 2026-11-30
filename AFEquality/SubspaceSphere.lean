/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SubspaceChart

/-! Isometric inclusion of a coordinate subspace and its unit sphere in ambient space. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set
open scoped RealInnerProductSpace Pointwise

variable {n q : ℕ} (S : Submodule ℝ (Space n)) (d : Module.finrank ℝ S = q)

/-- The isometric embedding adjoint to the orthogonal coordinate projection. -/
def includeCoordinates : Space q →ₗᵢ[ℝ] Space n :=
  S.subtypeₗᵢ.comp (((stdOrthonormalBasis ℝ S).reindex (finCongr d)).repr.symm.toLinearIsometry)

@[simp] theorem project_include (x : Space q) :
    orthogonalCoordinates S d (includeCoordinates S d x) = x := by
  simp [orthogonalCoordinates,includeCoordinates]

theorem inner_include (u : Space q) (x : Space n) :
    ⟪includeCoordinates S d u,x⟫ = ⟪u,orthogonalCoordinates S d x⟫ := by
  let b := ((stdOrthonormalBasis ℝ S).reindex (finCongr d)).repr
  change ⟪(b.symm u : Space n), x⟫ = ⟪u, b (S.orthogonalProjectionOnto x)⟫
  have h := b.inner_map_map (b.symm u) (S.orthogonalProjectionOnto x)
  simpa only [b.apply_symm_apply,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] using h.symm

def includeBody : Body q → Body n := linearImage (includeCoordinates S d).toLinearMap

@[simp] theorem project_includeBody (K : Body q) : orthogonalBody S d (includeBody S d K) = K := by
  apply SetLike.coe_injective
  change orthogonalCoordinates S d '' (includeCoordinates S d '' (K : Set _)) = _
  rw [image_image]
  simp

@[simp] theorem orthogonalBody_ball : orthogonalBody S d (ballBody n) = ballBody q := by
  apply SetLike.ext'
  ext x
  constructor
  · rintro ⟨y, hy,rfl⟩
    have h := S.norm_orthogonalProjectionOnto_apply_le y
    apply mem_closedBall_zero_iff.mpr
    change ‖((stdOrthonormalBasis ℝ S).reindex (finCongr d)).repr (S.orthogonalProjectionOnto y)‖ ≤ 1
    rw [LinearIsometryEquiv.norm_map]
    exact h.trans (mem_closedBall_zero_iff.mp hy)
  · intro hx
    refine ⟨includeCoordinates S d x, mem_closedBall_zero_iff.mpr ?_, project_include S d x⟩
    rw [LinearIsometry.norm_map]
    exact mem_closedBall_zero_iff.mp hx

@[simp] theorem orthogonalBody_point (v : Space n) :
    orthogonalBody S d (pointBody v) = pointBody (orthogonalCoordinates S d v) := by
  apply SetLike.coe_injective
  change orthogonalCoordinates S d '' {v} = _
  exact image_singleton

@[simp] theorem orthogonalBody_smul (a : ℝ) (K : Body n) :
    orthogonalBody S d (a • K) = a • orthogonalBody S d K := by
  apply SetLike.coe_injective
  change orthogonalCoordinates S d '' (a • (K : Set (Space n))) = a • orthogonalCoordinates S d '' (K : Set _)
  exact image_smul_set (orthogonalCoordinates S d) a (K : Set _)

@[simp] theorem orthogonalBody_add (K L : Body n) :
    orthogonalBody S d (K+L) = orthogonalBody S d K + orthogonalBody S d L := linearImage_add ..

@[simp] theorem orthogonalBody_sum {ι : Type*} (s : Finset ι) (K : ι → Body n) :
    orthogonalBody S d (∑ i ∈ s, K i) = ∑ i ∈ s, orthogonalBody S d (K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [orthogonalBody]
  | insert i s hi h => simp [Finset.sum_insert,hi,h]

/-- Inclusion of the lower-dimensional coordinate sphere as a great subsphere. -/
def includeSphere (u : Sphere q) : Sphere n := ⟨includeCoordinates S d u.val,
  mem_sphere_zero_iff_norm.mpr (((includeCoordinates S d).norm_map _).trans (mem_sphere_zero_iff_norm.mp u.property))⟩

theorem continuous_includeSphere : Continuous (includeSphere S d) :=
  ((includeCoordinates S d).continuous.comp continuous_subtype_val).subtype_mk _

theorem injective_includeSphere : Function.Injective (includeSphere S d) :=
  fun _ _ h => Subtype.ext ((includeCoordinates S d).injective (congrArg ((↑) : Sphere n → Space n) h))

/-- Ambient support functions on the great subsphere are precisely support functions of projections. -/
theorem sphereSupport_include (K : Body n) (u : Sphere q) :
    sphereSupport K (includeSphere S d u) = sphereSupport (orthogonalBody S d K) u := by
  change sSup ((innerSL ℝ (includeCoordinates S d u.val)) '' (K : Set _)) =
    sSup ((innerSL ℝ u.val) '' (orthogonalCoordinates S d '' (K : Set _)))
  rw [image_image]
  exact congrArg sSup (image_congr fun x _ => inner_include S d u.val x)

end AFEquality.SubspaceProduct
