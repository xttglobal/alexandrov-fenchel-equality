/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SubcriticalPairing
import AFEquality.SubspaceSphere

/-! Intrinsic degeneracies on a critical subfamily give global degenerate pairs for the AF pairing. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set
open scoped InnerProductSpace

variable {k n r q : ℕ}

private theorem include_mem (S : Submodule ℝ (Space n)) (d : Module.finrank ℝ S = r) (K : Body r) :
    (includeBody S d K : Set (Space n)) ⊆ (S : Set (Space n)) := by
  rintro _ ⟨x,_,rfl⟩
  exact (((stdOrthonormalBasis ℝ S).reindex (finCongr d)).repr.symm x).property

private theorem include_direction (S : Submodule ℝ (Space n)) (d : Module.finrank ℝ S = r) (K : Body r) :
    (affineSpan ℝ (includeBody S d K : Set (Space n))).direction ≤ S := by
  exact (AffineSubspace.direction_le (affineSpan_le_of_subset_coe (s₁ := S.toAffineSubspace)
    (include_mem S d K))).trans_eq S.toAffineSubspace_direction

private theorem orthogonal_include_zero (S : Submodule ℝ (Space n)) (d : Module.finrank ℝ S = r)
    (c : Module.finrank ℝ Sᗮ = q) (K : Body r) :
    orthogonalBody Sᗮ c (includeBody S d K) = pointBody 0 := by
  apply SetLike.ext'
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact complementCoordinates_eq_zero S c (include_mem S d K hy)
  · rintro (rfl : x = 0)
    obtain ⟨y,hy⟩ := (includeBody S d K).nonempty
    exact ⟨y,hy,complementCoordinates_eq_zero S c (include_mem S d K hy)⟩

/-- Removing a critical index set plus one freely varied body in its span leaves one free slot in
the orthogonal factor. -/
theorem critical_complement_dimension (C : Fin k → Body (k+2)) (I : Finset (Fin k))
    (d : collectionRank C I = I.card+1) : Module.finrank ℝ (collectionSpan C I)ᗮ = Iᶜ.card+1 := by
  have h := (collectionSpan C I).finrank_add_finrank_orthogonal
  change collectionRank C I + _ = _ at h
  have card : Iᶜ.card + I.card = k := by simp
  simp only [d, finrank_euclideanSpace, Fintype.card_fin] at h
  omega

/-- A test body in a critical subspace pairs with any other ambient body by multiplying its
intrinsic mixed volume by the mixed volume of the other test and projected remaining references. -/
theorem afVolume_intrinsic_test (C : Fin k → Body (k+2)) (I : Finset (Fin k))
    (d : collectionRank C I = I.card+1) (M : Body (I.card+1)) (X : Body (k+2)) :
    let S := collectionSpan C I
    let π := orthogonalBody Sᗮ (critical_complement_dimension C I d)
    ((k+2).choose (I.card+1) : ℝ) * afVolume (includeBody S d M) X C =
      mixedVolume (Fin.cons M (orthogonalBody S d ∘ C ∘ I.orderEmbOfFin rfl)) *
      mixedVolume (Fin.cons (π X) (π ∘ C ∘ Iᶜ.orderEmbOfFin rfl)) := by
  dsimp only
  let S := collectionSpan C I
  let B := includeBody S d M
  let A := C ∘ I.orderEmbOfFin rfl
  let R := C ∘ Iᶜ.orderEmbOfFin rfl
  let selected : Fin (I.card+1) → Body (k+2) := Fin.cons B A
  have hA : ∀ i : Fin (I.card+1), (affineSpan ℝ (selected i : Set (Space (k+2)))).direction ≤ S := by
    intro i
    refine Fin.cases (include_direction S d M) (fun j => ?_) i
    exact Finset.le_sup (f := fun z => (affineSpan ℝ (C z : Set (Space (k+2)))).direction) (I.orderEmbOfFin_mem rfl j)
  have hperm : (List.ofFn (Fin.cons B (Fin.cons X C))).Perm
      (List.ofFn (Fin.cons X R) ++ List.ofFn (Fin.cons B A)) := by
    simp only [List.ofFn_cons, List.cons_append]
    exact (((partition_list C I).cons X).cons B).trans
      ((List.Perm.swap X B _).trans (List.perm_middle.symm.cons X))
  have card : Iᶜ.card + I.card = k := by simp
  have h := mixedVolume_of_partition (n := k+2) (q := Iᶜ.card+1) (r := I.card+1) (by omega)
    S d (critical_complement_dimension C I d) _ (Fin.cons B A) _ hA hperm
  have mapCons {m l : ℕ} (f : Body (k+2) → Body l) (K : Body (k+2)) (D : Fin m → Body (k+2)) :
      f ∘ Fin.cons K D = Fin.cons (f K) (f ∘ D) := by funext j; exact Fin.cases rfl (fun _ => rfl) j
  rw [mapCons,mapCons] at h
  simpa only [B, A, R, S, afVolume, project_includeBody] using h

/-- Intrinsically equal pairings against the critical subfamily give identical pairings against
every ambient test body. -/
theorem equal_pairings_of_intrinsic (C : Fin k → Body (k+2)) (I : Finset (Fin k))
    (d : collectionRank C I = I.card+1) (M N : Body (I.card+1))
    (h : mixedVolume (Fin.cons M (orthogonalBody (collectionSpan C I) d ∘ C ∘ I.orderEmbOfFin rfl)) =
      mixedVolume (Fin.cons N (orthogonalBody (collectionSpan C I) d ∘ C ∘ I.orderEmbOfFin rfl)))
    (X : Body (k+2)) : afVolume (includeBody (collectionSpan C I) d M) X C =
      afVolume (includeBody (collectionSpan C I) d N) X C := by
  have hk := I.card_le_univ.trans_eq (Fintype.card_fin k)
  have hp : (((k+2).choose (I.card+1) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show I.card+1 ≤ k+2 by omega)).ne'
  apply mul_left_cancel₀ hp
  rw [afVolume_intrinsic_test C I d M X,afVolume_intrinsic_test C I d N X,h]

/-- A pair in any critical subspace with a common intrinsic pairing and distinct translation
classes is a degenerate pair for the full reference tuple, in particular for maximal critical sets. -/
theorem degeneratePair_of_intrinsic (C : Fin k → Body (k+2)) (I : Finset (Fin k))
    (d : collectionRank C I = I.card+1) (M N : Body (I.card+1))
    (ht : ¬ ∃ v, M = N + pointBody v)
    (h : mixedVolume (Fin.cons M (orthogonalBody (collectionSpan C I) d ∘ C ∘ I.orderEmbOfFin rfl)) =
      mixedVolume (Fin.cons N (orthogonalBody (collectionSpan C I) d ∘ C ∘ I.orderEmbOfFin rfl))) :
    DegeneratePair C (includeBody (collectionSpan C I) d M) (includeBody (collectionSpan C I) d N) := by
  let S := collectionSpan C I
  let c := critical_complement_dimension C I d
  refine ⟨?_,?_,equal_pairings_of_intrinsic C I d M N h _⟩
  · rintro ⟨v,hv⟩
    apply ht
    exact ⟨orthogonalCoordinates S d v, by simpa [S] using congrArg (orthogonalBody S d) hv⟩
  · have h0 := afVolume_intrinsic_test C I d M (includeBody S d N)
    have he := orthogonal_include_zero S d c N
    dsimp only at h0
    rw [he, mixedVolume_point (i := 0) (v := 0) (Fin.cons_zero ..), mul_zero] at h0
    have hk := I.card_le_univ.trans_eq (Fintype.card_fin k)
    have hp : (((k+2).choose (I.card+1) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (show I.card+1 ≤ k+2 by omega)).ne'
    exact (mul_eq_zero.mp h0).resolve_left hp

end AFEquality.SubspaceProduct
