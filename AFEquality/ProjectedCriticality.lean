/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RankEqualProduct
import AFEquality.EssentialCriterion

/-! Intrinsic positivity and criticality of the two factors in the subcritical reduction. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped InnerProductSpace Pointwise

variable {n k r q l : ℕ}

private theorem direction_image (T : Space n →ₗ[ℝ] Space r) (K : Body n) :
    (affineSpan ℝ (linearImage T K : Set (Space r))).direction =
      ((affineSpan ℝ (K : Set (Space n))).direction).map T := by
  rw [direction_affineSpan, direction_affineSpan]
  exact T.toAffineMap.map_vectorSpan.symm

/-- The direction space of a projected, reindexed collection is the image of its direction space. -/
theorem collectionSpan_image_reindex (T : Space n →ₗ[ℝ] Space r) (D : Fin k → Body n)
    (e : Fin l ↪ Fin k) (J : Finset (Fin l)) :
    collectionSpan (linearImage T ∘ D ∘ e) J = (collectionSpan D (J.map e)).map T := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [collectionSpan]
  | insert i J hi ih =>
    unfold collectionSpan at ih ⊢
    rw [Finset.map_insert, Finset.sup_insert, Finset.sup_insert, Submodule.map_sup, ← ih]
    exact congrArg (· ⊔ _) (direction_image T (D (e i)))

/-- Intrinsic orthonormal coordinates preserve the rank of every direction space inside the subspace. -/
theorem finrank_map_inside (S W : Submodule ℝ (Space n)) (d : Module.finrank ℝ S = r)
    (hW : W ≤ S) : Module.finrank ℝ (W.map (orthogonalCoordinates S d)) = Module.finrank ℝ W := by
  let b := ((stdOrthonormalBasis ℝ S).reindex (finCongr d)).repr
  let f := (orthogonalCoordinates S d).comp W.subtype
  have val (x : W) : f x = b ⟨x.val,hW x.property⟩ := by
    change b (S.orthogonalProjectionOnto (x : Space n)) = _
    exact congrArg b (S.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x.val,hW x.property⟩)
  have inj : Function.Injective f := by
    intro x y h
    rw [val, val] at h
    exact Subtype.ext (congrArg ((↑) : S → Space n) (b.injective h))
  have he : LinearMap.range f = W.map (orthogonalCoordinates S d) := by simp [f, LinearMap.range_comp]
  rw [← he]
  exact (LinearEquiv.ofInjective f inj).finrank_eq.symm

private theorem finrank_map_complement (S W : Submodule ℝ (Space n))
    (c : Module.finrank ℝ Sᗮ = q) :
    Module.finrank ℝ (W.map (orthogonalCoordinates Sᗮ c)) =
      Module.finrank ℝ (Sᗮ ⊓ (S ⊔ W) : Submodule ℝ (Space n)) := by
  let T := orthogonalCoordinates Sᗮ c
  have vanish : S.map T = ⊥ := by
    apply le_antisymm _ bot_le
    rintro _ ⟨x, hx, rfl⟩
    exact complementCoordinates_eq_zero S c hx
  have hsup : S ⊔ (Sᗮ ⊓ (S ⊔ W)) = S ⊔ W :=
    Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection le_sup_left
  have h := congrArg (Submodule.map T) hsup
  simp only [Submodule.map_sup, vanish, bot_sup_eq] at h
  rw [← h]
  exact finrank_map_inside Sᗮ _ c inf_le_left

/-- Orthogonal projection along a subfamily lowers the rank by the dimension already contributed
by that subfamily. The surviving directions are exactly those in the orthogonal complement. -/
theorem projected_collection_rank (D : Fin k → Body n) (I : Finset (Fin k))
    (c : Module.finrank ℝ (collectionSpan D I)ᗮ = q) (e : Fin l ↪ Fin k) (J : Finset (Fin l)) :
    collectionRank (orthogonalBody (collectionSpan D I)ᗮ c ∘ D ∘ e) J =
      Module.finrank ℝ ((collectionSpan D I)ᗮ ⊓ collectionSpan D (I ∪ J.map e) : Submodule ℝ (Space n)) := by
  rw [collectionRank, orthogonalBody, collectionSpan_image_reindex, finrank_map_complement, collectionSpan_union]

private theorem selected_subset (I : Finset (Fin k)) (J : Finset (Fin I.card)) :
    J.map (I.orderEmbOfFin rfl).toEmbedding ⊆ I := by
  rintro _ hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
  exact I.orderEmbOfFin_mem _ i

/-- Essentiality descends to the intrinsic tuple of any rank-equal selection. -/
theorem intrinsic_essential (D : Fin k → Body n) (I : Finset (Fin k))
    (d : collectionRank D I = I.card) (hc : EssentialCollection D) :
    EssentialCollection (orthogonalBody (collectionSpan D I) d ∘ D ∘ I.orderEmbOfFin rfl) := by
  let e := (I.orderEmbOfFin rfl).toEmbedding
  intro J
  have hb := hc (J.map e)
  rw [Finset.card_map] at hb
  change J.card ≤ collectionRank (linearImage (orthogonalCoordinates (collectionSpan D I) d) ∘ D ∘ e) J
  rw [collectionRank, collectionSpan_image_reindex, finrank_map_inside _ _ d
    (collectionSpan_mono D (selected_subset I J))]
  exact hb

private theorem positive_in_any_dimension (D : Fin r → Body r) (h : EssentialCollection D) :
    0 < mixedVolume D := by
  cases r with
  | zero =>
    simp only [mixedVolume, List.ofFn_zero, volumeDifferences, List.foldr_nil, Nat.factorial_zero,
      Nat.cast_one, div_one]
    change 0 < (volume ({0} : Set (Space 0))).toReal
    rw [volume_euclideanSpace_eq_dirac]
    simp
  | succ m => exact (mixedVolume_pos_iff_essentialCollection D).mpr h

/-- The intrinsic factor in the product formula is positive for every rank-equal subfamily of an
essential reference collection. This includes the empty family, in dimension zero. -/
theorem intrinsic_mixedVolume_pos (D : Fin k → Body n) (I : Finset (Fin k))
    (d : collectionRank D I = I.card) (hc : EssentialCollection D) :
    0 < mixedVolume (orthogonalBody (collectionSpan D I) d ∘ D ∘ I.orderEmbOfFin rfl) :=
  positive_in_any_dimension _ (intrinsic_essential D I d hc)

/-- Complementary dimension for a reference tuple of arbitrary length. -/
theorem reference_complement_dimension (D : Fin k → Body n) (I : Finset (Fin k))
    (d : collectionRank D I = I.card) : Module.finrank ℝ (collectionSpan D I)ᗮ = n-I.card := by
  have h := (collectionSpan D I).finrank_add_finrank_orthogonal
  change collectionRank D I + _ = _ at h
  simp only [d, finrank_euclideanSpace, Fintype.card_fin] at h
  omega

/-- The maximal rank-equal subfamily has positive intrinsic mixed volume. All the remaining
reference bodies, projected to the orthogonal complement, form a critical collection. -/
theorem exists_rank_equal_positive_critical (D : Fin k → Body n) (hc : EssentialCollection D) :
    ∃ (I : Finset (Fin k)) (d : collectionRank D I = I.card),
      (∀ J, collectionRank D J = J.card → J ⊆ I) ∧
      0 < mixedVolume (orthogonalBody (collectionSpan D I) d ∘ D ∘ I.orderEmbOfFin rfl) ∧
      CriticalCollection (orthogonalBody (collectionSpan D I)ᗮ (reference_complement_dimension D I d) ∘
        D ∘ Iᶜ.orderEmbOfFin rfl) := by
  obtain ⟨I,d,hm,hd⟩ := exists_maximal_rank_equal hc
  refine ⟨I,d,hm,intrinsic_mixedVolume_pos D I d hc,?_⟩
  let e := (Iᶜ.orderEmbOfFin rfl).toEmbedding
  intro J hj
  change J.card+1 ≤ collectionRank (orthogonalBody (collectionSpan D I)ᗮ _ ∘ D ∘ e) J
  rw [projected_collection_rank]
  have disj : Disjoint I (J.map e) := by
    apply Finset.disjoint_left.mpr
    intro x hx hm
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hm
    exact (Finset.mem_compl.mp (Iᶜ.orderEmbOfFin_mem rfl i)) hx
  simpa using hd (J.map e) (hj.map) disj

end AFEquality.SubspaceProduct
