/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SubspaceChart
import AFEquality.SubspaceProduct
import AFEquality.CriticalCollections
import Mathlib.Data.Finset.Sort

/-! The Euclidean mixed-volume product formula for an arbitrary rank-equal subfamily. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set
open scoped InnerProductSpace Pointwise

variable {n q r : ℕ}

private theorem project_splitting (S : Submodule ℝ (Space n)) (d : Module.finrank ℝ S = r)
    (c : Module.finrank ℝ Sᗮ = q) : projectBody (splitting S d c) = orthogonalBody Sᗮ c := by
  have h : ((LinearMap.fst ℝ _ _).comp (splitting S d c).toLinearMap) = orthogonalCoordinates Sᗮ c := by
    ext1 x
    exact congrArg Prod.fst (splitting_apply S d c x)
  rw [projectBody, h, orthogonalBody]

private theorem translate_lift (S : Submodule ℝ (Space n)) (d : Module.finrank ℝ S = r)
    (c : Module.finrank ℝ Sᗮ = q) (K : Body n)
    (hf : (affineSpan ℝ (K : Set (Space n))).direction ≤ S) :
    ∃ v, liftBody (splitting S d c) (orthogonalBody S d K) + pointBody v = K := by
  let e := splitting S d c
  obtain ⟨a, ha⟩ := K.nonempty
  have base {x} (hx : x ∈ K) : orthogonalCoordinates Sᗮ c x = orthogonalCoordinates Sᗮ c a := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply complementCoordinates_eq_zero S c
    apply hf
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ (s := (K : Set (Space n))) hx ha
  refine ⟨e.symm (orthogonalCoordinates Sᗮ c a,0), ?_⟩
  have point {x} (hx : x ∈ K) :
      e.symm (0,orthogonalCoordinates S d x) + e.symm (orthogonalCoordinates Sᗮ c a,0) = x := by
    apply e.injective
    rw [map_add, e.apply_symm_apply, e.apply_symm_apply, splitting_apply, base hx]
    simp
  apply SetLike.ext'
  ext x
  constructor
  · rintro ⟨_, ⟨_,⟨y, hy, rfl⟩,rfl⟩, _, he, rfl⟩
    obtain rfl : _ = _ := he
    change e.symm (0,orthogonalCoordinates S d y) + e.symm (orthogonalCoordinates Sᗮ c a,0) ∈ K
    rwa [point hy]
  · intro hx
    exact ⟨_, ⟨_,⟨x,hx,rfl⟩,rfl⟩, _, rfl, point hx⟩

private theorem translate_append (A : Fin r → Body (q+r)) (B : Fin q → Body (q+r))
    (v : Fin r → Space (q+r)) :
    mixedVolume (Fin.append B (fun i => A i + pointBody (v i))) = mixedVolume (Fin.append B A) := by
  let w : Fin (q+r) → Space (q+r) := Fin.append (fun _ => 0) v
  have eq : Fin.append B (fun i => A i + pointBody (v i)) =
      fun j => Fin.append B A j + pointBody (w j) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [w, Fin.append_left]
      change B i = B i + 0
      simp
    · simp [w]
  rw [eq, mixedVolume, volumeDifferences_translate_references]
  rfl

/-- Arbitrary compact convex bodies in parallel affine copies of a fixed subspace satisfy the
orthogonal product formula. The intrinsic factor is computed on their projections to the subspace. -/
theorem mixedVolume_subspace_product (S : Submodule ℝ (Space (q+r))) (d : Module.finrank ℝ S = r)
    (A : Fin r → Body (q+r)) (B : Fin q → Body (q+r))
    (hA : ∀ i, (affineSpan ℝ (A i : Set (Space (q+r)))).direction ≤ S) :
    ((q+r).choose r : ℝ) * mixedVolume (Fin.append B A) = mixedVolume (orthogonalBody S d ∘ A) *
      mixedVolume (orthogonalBody Sᗮ (complement_dimension S d) ∘ B) := by
  let c := complement_dimension S d
  let e := splitting S d c
  choose v hv using fun i => translate_lift S d c (A i) (hA i)
  have hraw := mixedVolume_product e (splitting_preserves_volume S d c) (orthogonalBody S d ∘ A) B
  have hre := translate_append (liftBody e ∘ orthogonalBody S d ∘ A) B v
  have hA' : (fun i => (liftBody e ∘ orthogonalBody S d ∘ A) i + pointBody (v i)) = A := funext hv
  rw [hA'] at hre
  rw [hre]
  simpa only [e, project_splitting] using hraw

private def reorder (I : Finset (Fin (q+r))) (hq : Iᶜ.card = q) (hr : I.card = r) :
    Equiv.Perm (Fin (q+r)) := by
  let f := Fin.append (Iᶜ.orderEmbOfFin hq) (I.orderEmbOfFin hr)
  refine Equiv.ofBijective f ⟨Fin.append_injective_iff.mpr ⟨(Iᶜ.orderEmbOfFin hq).injective,
    (I.orderEmbOfFin hr).injective, ?_⟩, ?_⟩
  · intro i j h
    have hi := Iᶜ.orderEmbOfFin_mem hq i
    rw [h, Finset.mem_compl] at hi
    exact hi (I.orderEmbOfFin_mem hr j)
  · intro x
    by_cases hx : x ∈ I
    · obtain ⟨j, hj⟩ := (I.orderIsoOfFin hr).surjective ⟨x,hx⟩
      exact ⟨Fin.natAdd q j, (Fin.append_right ..).trans (congrArg Subtype.val hj)⟩
    · obtain ⟨i, hi⟩ := (Iᶜ.orderIsoOfFin hq).surjective ⟨x,Finset.mem_compl.mpr hx⟩
      exact ⟨Fin.castAdd r i, (Fin.append_left ..).trans (congrArg Subtype.val hi)⟩

private theorem rank_equal_product_aux (hn : n = q+r) (D : Fin n → Body n) (I : Finset (Fin n))
    (hq : Iᶜ.card = q) (hr : I.card = r) (d : collectionRank D I = r)
    (c : Module.finrank ℝ (collectionSpan D I)ᗮ = q) :
    (n.choose r : ℝ) * mixedVolume D =
      mixedVolume (orthogonalBody (collectionSpan D I) d ∘ D ∘ I.orderEmbOfFin hr) *
      mixedVolume (orthogonalBody (collectionSpan D I)ᗮ c ∘ D ∘ Iᶜ.orderEmbOfFin hq) := by
  subst n
  let B := D ∘ Iᶜ.orderEmbOfFin hq
  let A := D ∘ I.orderEmbOfFin hr
  have eq : D ∘ reorder I hq hr = Fin.append B A := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [reorder, B, A]
  have hf := mixedVolume_subspace_product (collectionSpan D I) d A B (fun i =>
    Finset.le_sup (f := fun j => (affineSpan ℝ (D j : Set (Space (q+r)))).direction)
      (I.orderEmbOfFin_mem hr i))
  rw [← eq, mixedVolume_perm] at hf
  exact hf

/-- Dimension of the complementary factor for a rank-equal index set. -/
theorem rank_equal_complement_dimension (D : Fin n → Body n) (I : Finset (Fin n))
    (d : collectionRank D I = I.card) : Module.finrank ℝ (collectionSpan D I)ᗮ = Iᶜ.card := by
  apply Submodule.finrank_add_finrank_orthogonal'
  change collectionRank D I + Iᶜ.card = _
  simp [d, finrank_euclideanSpace]

/-- For any ordered ambient tuple and any rank-equal subfamily, mixed volume factors into its
intrinsic mixed volume and the mixed volume of all other slots projected to its orthogonal complement. -/
theorem mixedVolume_rank_equal_subfamily (D : Fin n → Body n) (I : Finset (Fin n))
    (d : collectionRank D I = I.card) :
    (n.choose I.card : ℝ) * mixedVolume D =
      mixedVolume (orthogonalBody (collectionSpan D I) d ∘ D ∘ I.orderEmbOfFin rfl) *
      mixedVolume (orthogonalBody (collectionSpan D I)ᗮ (rank_equal_complement_dimension D I d) ∘
        D ∘ Iᶜ.orderEmbOfFin rfl) :=
  rank_equal_product_aux (by simp) D I rfl rfl d _

end AFEquality.SubspaceProduct
