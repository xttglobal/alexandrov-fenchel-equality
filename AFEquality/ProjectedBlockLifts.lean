/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MaximalBlockSupport
import AFEquality.CriticalProjectionBlocks
import AFEquality.LinearImages

/-! Lifting the blocks that survive projection. Equidimensional block
projections preserve the intrinsic balance. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set
variable {n p r t d : ℕ}

theorem include_project_of_mem (S : Submodule ℝ (Space n)) (s : Module.finrank ℝ S = r)
    {x : Space n} (mem : x ∈ S) : includeCoordinates S s (orthogonalCoordinates S s x) = x := by
  have inRange := (includeCoordinates_range S s).symm.le mem
  obtain ⟨v,rfl⟩ := inRange
  exact congrArg _ (project_include _ _ _)

def betweenBlockCoordinates (L : Space n →ₗ[ℝ] Space p) (S : Submodule ℝ (Space n))
    (s : Module.finrank ℝ S = r) (s' : Module.finrank ℝ (S.map L) = t) : Space r →ₗ[ℝ] Space t :=
  (orthogonalCoordinates (S.map L) s').comp (L.comp (includeCoordinates S s).toLinearMap)

theorem betweenBlockCoordinates_surjective (L : Space n →ₗ[ℝ] Space p) (S : Submodule ℝ (Space n))
    (s : Module.finrank ℝ S = r) (s' : Module.finrank ℝ (S.map L) = t) :
    Function.Surjective (betweenBlockCoordinates L S s s') := by
  intro y
  have mem : includeCoordinates (S.map L) s' y ∈ S.map L := (includeCoordinates_range _ _).le ⟨y,rfl⟩
  obtain ⟨x,hx,eq⟩ := mem
  refine ⟨orthogonalCoordinates S s x,?_⟩
  change orthogonalCoordinates (S.map L) s' (L (includeCoordinates S s (orthogonalCoordinates S s x))) = y
  rw [include_project_of_mem _ _ hx,eq,project_include]

theorem block_projection_commutes (L : Space n →ₗ[ℝ] Space p) (S : Submodule ℝ (Space n))
    (s : Module.finrank ℝ S = r) (s' : Module.finrank ℝ (S.map L) = t) (P : Body r) :
    linearImage L (includeBody S s P) =
      includeBody (S.map L) s' (linearImage (betweenBlockCoordinates L S s s') P) := by
  apply SetLike.coe_injective
  change L '' ((includeCoordinates S s) '' (P : Set (Space r))) = (includeCoordinates (S.map L) s') '' ((betweenBlockCoordinates L S s s') '' (P : Set (Space r)))
  rw [image_image,image_image]
  apply image_congr fun x _ => ?_
  have mem : L (includeCoordinates S s x) ∈ S.map L :=
    ⟨_,(includeCoordinates_range S s).le ⟨x,rfl⟩,rfl⟩
  exact (include_project_of_mem (S.map L) s' mem).symm

/-- Any projected block body can be lifted to the original intrinsic
coordinates, including when the projection drops a dimension. -/
theorem exists_body_block_lift (L : Space n →ₗ[ℝ] Space p) (S : Submodule ℝ (Space n))
    (s : Module.finrank ℝ S = r) (s' : Module.finrank ℝ (S.map L) = t) (P : Body t) :
    ∃ M : Body r, linearImage (betweenBlockCoordinates L S s s') M = P ∧
      linearImage L (includeBody S s M) = includeBody (S.map L) s' P := by
  let f := betweenBlockCoordinates L S s s'
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (betweenBlockCoordinates_surjective L S s s'))
  let M := linearImage g P
  have eq : linearImage f M = P := by
    apply SetLike.coe_injective
    change f '' (g '' (P : Set _)) = _
    rw [image_image]
    change (f.comp g) '' (P : Set (Space t)) = _
    rw [hg]
    exact image_id _
  exact ⟨M,eq,(block_projection_commutes L S s s' M).trans (congrArg _ eq)⟩

private theorem projected_slot_translate (L : Space n →ₗ[ℝ] Space p) (S : Submodule ℝ (Space n))
    (s : Module.finrank ℝ S = r) (s' : Module.finrank ℝ (S.map L) = t)
    (K : Body n) (inside : (affineSpan ℝ (K : Set (Space n))).direction ≤ S) :
    ∃ w, orthogonalBody (S.map L) s' (linearImage L K) =
      linearImage (betweenBlockCoordinates L S s s') (orthogonalBody S s K) + pointBody w := by
  obtain ⟨v,eq⟩ := translated_include_projection S s K inside
  refine ⟨orthogonalCoordinates (S.map L) s' (L v),?_⟩
  have linPt : linearImage L (pointBody v) = pointBody (L v) := SetLike.coe_injective image_singleton
  conv_lhs => rw [eq,linearImage_add,linPt,orthogonalBody_add,orthogonalBody_point]
  rw [block_projection_commutes L S s s',project_includeBody]

/-- An intrinsic null difference on a surviving projected block lifts to an
intrinsically balanced pair on the original block, with exactly the given
projections of both ambient summands. -/
theorem lift_balanced_equal_dimensional_block (L : Space n →ₗ[ℝ] Space p) (S : Submodule ℝ (Space n))
    (s : Module.finrank ℝ S = d+1) (s' : Module.finrank ℝ (S.map L) = d+1)
    (A : Fin d → Body n) (inside : ∀ j, (affineSpan ℝ (A j : Set (Space n))).direction ≤ S)
    (P Q : Body (d+1)) (bal : mixedVolume (Fin.cons P (orthogonalBody (S.map L) s' ∘ linearImage L ∘ A)) =
      mixedVolume (Fin.cons Q (orthogonalBody (S.map L) s' ∘ linearImage L ∘ A))) :
    ∃ M N : Body (d+1), linearImage L (includeBody S s M) = includeBody (S.map L) s' P ∧
      linearImage L (includeBody S s N) = includeBody (S.map L) s' Q ∧
      mixedVolume (Fin.cons M (orthogonalBody S s ∘ A)) = mixedVolume (Fin.cons N (orthogonalBody S s ∘ A)) := by
  let f := betweenBlockCoordinates L S s s'
  let D := orthogonalBody S s ∘ A
  obtain ⟨M,pe,pm⟩ := exists_body_block_lift L S s s' P
  obtain ⟨N,qe,qn⟩ := exists_body_block_lift L S s s' Q
  choose w hw using fun j => projected_slot_translate L S s s' (A j) (inside j)
  have fam : orthogonalBody (S.map L) s' ∘ linearImage L ∘ A = fun j => linearImage f (D j)+pointBody (w j) := funext hw
  rw [fam,mixedVolume_translate_references,mixedVolume_translate_references] at bal
  have identity (X : Body (d+1)) : mixedVolume (Fin.cons (linearImage f X) (linearImage f ∘ D)) =
      |LinearMap.det f| * mixedVolume (Fin.cons X D) := by
    rw [← mixedVolume_linearImage]
    exact congrArg mixedVolume (funext fun j => Fin.cases rfl (fun _ => rfl) j)
  change linearImage f M = P at pe
  change linearImage f N = Q at qe
  change mixedVolume (Fin.cons P (linearImage f ∘ D))=mixedVolume (Fin.cons Q (linearImage f ∘ D)) at bal
  rw [← pe,← qe,identity,identity] at bal
  have surj := betweenBlockCoordinates_surjective L S s s'
  have nonzero : LinearMap.det f ≠ 0 := (LinearEquiv.ofBijective f ⟨LinearMap.injective_iff_surjective.mpr surj,surj⟩).isUnit_det'.ne_zero
  exact ⟨M,N,pm,qn,mul_left_cancel₀ (abs_ne_zero.mpr nonzero) bal⟩

end AFEquality.SubspaceProduct
