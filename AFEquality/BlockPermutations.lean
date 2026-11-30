/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BlockPresentations
import AFEquality.ProjectedBlockLifts
import AFEquality.SignedCriticalBlocks

/-! Invariance of the fixed-scale block decomposition under reference
permutations. Working with the included bodies makes the ordering
of the chosen intrinsic orthonormal basis immaterial. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {n k : ℕ}

structure AmbientBalancedBlock {C : Fin k → Body (k+2)} (I : BlockIndex C) where
  P : Body (k+2)
  Q : Body (k+2)
  insideP : (P : Set (Space (k+2))) ⊆ collectionSpan C I.val
  insideQ : (Q : Set (Space (k+2))) ⊆ collectionSpan C I.val
  balance : ∀ T, afVolume P T C=afVolume Q T C

theorem included_inside (S : Submodule ℝ (Space n)) {r : ℕ} (s : Module.finrank ℝ S=r) (P : Body r) :
    (includeBody S s P : Set (Space n)) ⊆ S := by
  rintro _ ⟨v,_,rfl⟩
  exact (includeCoordinates_range S s).le ⟨v,rfl⟩

def BalancedBlock.toAmbient {C : Fin k → Body (k+2)} {I : BlockIndex C} (g : BalancedBlock I) :
    AmbientBalancedBlock I :=
  ⟨I.embed g.P,I.embed g.Q,included_inside _ _ _,included_inside _ _ _,
    equal_pairings_of_intrinsic C I.val I.property.2.1 g.P g.Q g.balance⟩

theorem include_project_body_of_subset (S : Submodule ℝ (Space n)) {r : ℕ} (s : Module.finrank ℝ S=r)
    (P : Body n) (inside : (P : Set (Space n)) ⊆ S) : includeBody S s (orthogonalBody S s P)=P := by
  apply SetLike.coe_injective
  change (includeCoordinates S s) '' ((orthogonalCoordinates S s) '' (P : Set _)) = _
  rw [image_image]
  exact (image_congr (fun x hx => include_project_of_mem S s (inside hx))).trans (image_id _)

def AmbientBalancedBlock.toIntrinsic {C : Fin k → Body (k+2)} (hc : CriticalCollection C)
    {I : BlockIndex C} (g : AmbientBalancedBlock I) : BalancedBlock I := by
  let S := collectionSpan C I.val
  let p := orthogonalBody S I.property.2.1
  refine ⟨p g.P,p g.Q,?_⟩
  have a := afVolume_intrinsic_test C I.val I.property.2.1 (p g.P) (ballBody _)
  have b := afVolume_intrinsic_test C I.val I.property.2.1 (p g.Q) (ballBody _)
  have p1 := include_project_body_of_subset S I.property.2.1 g.P g.insideP
  have p2 := include_project_body_of_subset S I.property.2.1 g.Q g.insideQ
  change includeBody S I.property.2.1 (p g.P)=g.P at p1
  change includeBody S I.property.2.1 (p g.Q)=g.Q at p2
  dsimp only at a b
  rw [p1,g.balance] at a
  rw [p2] at b
  exact mul_right_cancel₀ (critical_block_nondegeneracy C I.val hc I.property.2.1).1.ne' (a.symm.trans b)

set_option maxHeartbeats 800000 in
theorem AmbientBalancedBlock.intrinsic_eval {C : Fin k → Body (k+2)} (hc : CriticalCollection C)
    {I : BlockIndex C} (g : AmbientBalancedBlock I) (x : Space (k+2)) :
    (g.toIntrinsic hc).eval x = h g.P x-h g.Q x := by
  change h (includeBody _ _ (orthogonalBody _ _ g.P)) _ - h (includeBody _ _ (orthogonalBody _ _ g.Q)) _ = _
  rw [include_project_body_of_subset _ _ _ g.insideP,include_project_body_of_subset _ _ _ g.insideQ]

theorem collectionSpan_permute (C : Fin k → Body n) (e : Equiv.Perm (Fin k)) (I : Finset (Fin k)) :
    collectionSpan (C ∘ e) I = collectionSpan C (I.map e.toEmbedding) := by
  rw [collectionSpan,collectionSpan,Finset.sup_map]
  rfl

theorem critical_permute (C : Fin k → Body n) (e : Equiv.Perm (Fin k)) (hc : CriticalCollection C) :
    CriticalCollection (C ∘ e) := by
  intro I hi
  have h := hc (I.map e.toEmbedding) hi.map
  rwa [Finset.card_map,collectionRank,← collectionSpan_permute] at h

theorem maximal_permute_iff (C : Fin k → Body n) (e : Equiv.Perm (Fin k)) (I : Finset (Fin k)) :
    MaximalCriticalSet (C ∘ e) I ↔ MaximalCriticalSet C (I.map e.toEmbedding) := by
  classical
  have tight (J : Finset (Fin k)) : collectionRank (C ∘ e) J=J.card+1 ↔
        collectionRank C (J.map e.toEmbedding)=(J.map e.toEmbedding).card+1 := by
    rw [Finset.card_map,collectionRank,collectionRank,collectionSpan_permute]
  have undo (J : Finset (Fin k)) : (J.map e.symm.toEmbedding).map e.toEmbedding=J := by ext x; simp
  constructor
  · rintro ⟨ne,dim,mx⟩
    refine ⟨ne.map,(tight I).mp dim,fun J sub eq => ?_⟩
    have le : I ⊆ J.map e.symm.toEmbedding := by
      intro i hi
      exact Finset.mem_map.mpr ⟨e i,sub (Finset.mem_map_of_mem _ hi),e.symm_apply_apply _⟩
    have t := mx _ le ((tight _).mpr (by rwa [undo]))
    rw [← t,undo]
  · rintro ⟨ne,dim,mx⟩
    refine ⟨by simpa using ne,(tight I).mpr dim,fun J sub eq => ?_⟩
    exact Finset.map_injective e.toEmbedding (mx _ (Finset.map_subset_map.mpr sub) ((tight _).mp eq))

def blockPermutation (C : Fin k → Body (k+2)) (e : Equiv.Perm (Fin k)) :
    BlockIndex (C ∘ e) ≃ BlockIndex C where
  toFun I := ⟨I.val.map e.toEmbedding,(maximal_permute_iff C e I.val).mp I.property⟩
  invFun J := ⟨J.val.map e.symm.toEmbedding,(maximal_permute_iff C e _).mpr (by
    have e2 : (J.val.map e.symm.toEmbedding).map e.toEmbedding=J.val := by ext x; simp
    rw [e2]; exact J.property)⟩
  left_inv I := Subtype.ext (by ext x; simp)
  right_inv J := Subtype.ext (by ext x; simp)

theorem afVolume_permute_refs (C : Fin k → Body (k+2)) (e : Equiv.Perm (Fin k)) (P Q : Body (k+2)) :
    afVolume P Q (C ∘ e)=afVolume P Q C := by
  unfold afVolume mixedVolume
  simp only [List.ofFn_cons]
  rw [volumeDifferences_perm (((e.ofFn_comp_perm C).cons Q).cons P)]

theorem signed_decomposition_permute (C : Fin k → Body (k+2)) (hc : CriticalCollection C)
    (e : Equiv.Perm (Fin k)) (P Q : Body (k+2)) (dec : SignedBlockDecomposition (C ∘ e) P Q) :
    SignedBlockDecomposition C P Q := by
  obtain ⟨s,g,on⟩ := dec
  let E := blockPermutation C e
  let transfer (I : BlockIndex (C ∘ e)) : AmbientBalancedBlock (E I) := by
    let G := (g I).toAmbient
    have same : collectionSpan (C∘e) I.val=collectionSpan C (E I).val := collectionSpan_permute C e _
    refine ⟨G.P,G.Q,fun _ hx => same.le (G.insideP hx),fun _ hx => same.le (G.insideQ hx),fun T => ?_⟩
    simpa only [afVolume_permute_refs] using G.balance T
  have existsF (J : BlockIndex C) : ∃ b : BalancedBlock J, ∀ I : BlockIndex (C ∘ e), E I=J → ∀ x, b.eval x=(g I).eval x := by
    obtain ⟨I,rfl⟩ := E.surjective J
    refine ⟨(transfer I).toIntrinsic hc,fun K eq x => ?_⟩
    obtain rfl := E.injective eq
    exact (transfer K).intrinsic_eval hc x
  choose F per using existsF
  refine ⟨s,F,fun w hw => ?_⟩
  have m := mixedArea_list_perm (Fin.cons (ballBody _) (C∘e)) (Fin.cons (ballBody _) C) (by
    simp only [List.ofFn_cons]
    exact (e.ofFn_comp_perm C).cons _)
  have input := on w (m.symm ▸ hw)
  rw [← E.sum_comp (fun J => (F J).eval w.val)]
  exact input.trans (congrArg (⟪w.val,s⟫+·) (Finset.sum_congr rfl (fun I _ => (per (E I) I rfl w.val).symm)))

end AFEquality.SubspaceProduct
