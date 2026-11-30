/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChartDeletionPath
import AFEquality.NearSphereFrame

/-! Existence of the paths used for coarse polytopal approximations. -/

noncomputable section
namespace AFEquality.FacetMatrix
open Set

private theorem perm_critical {k n : ℕ} {C : Fin k → Body n}
    (critical : CriticalCollection C) (σ : Equiv.Perm (Fin k)) : CriticalCollection (C ∘ σ) := by
  intro I hi
  have h := critical (I.map σ.toEmbedding) (Finset.map_nonempty.mpr hi)
  rw [Finset.card_map,collectionRank,collectionSpan,Finset.sup_map] at h
  exact h

private theorem critical_of_enlargement {k n : ℕ} {Q P : Fin k → Body n}
    (hQ : CriticalCollection Q) (sub : ∀ i, (Q i : Set (Space n)) ⊆ (P i : Set (Space n))) :
    CriticalCollection P := by
  intro I hi
  apply (hQ I hi).trans
  apply Submodule.finrank_mono
  apply Finset.sup_le
  intro i he
  exact (AffineSubspace.direction_le (affineSpan_mono ℝ (sub i))).trans (Finset.le_sup (f := fun j => (affineSpan ℝ (P j : Set (Space n))).direction) he)

private theorem coordinate_deletion {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : SimpleFacetChart (m+3) ι) (C F : Fin (m+1) → Body (m+3)) (j : Fin (m+1))
    (p : Space (m+3)) (crit : CriticalCollection C) (poly : ∀ i, IsPolytope (C i))
    (polF : IsPolytope (F j)) (ref : ∀ i, faceRefines A.body (C i)) (refF : faceRefines A.body (F j))
    (equal : ∀ i, i ≠ j → C i = F i) (sub : (F j : Set (Space (m+3))) ⊆ (C j : Set (Space (m+3))))
    (survive : ∀ x ∈ (C j : Set (Space (m+3))).extremePoints ℝ, x ≠ p → x ∈ F j) :
    A.IsVertexDeletion C F := by
  classical
  let σ := Equiv.swap (0 : Fin (m+1)) j
  have sz : σ 0 = j := Equiv.swap_apply_left ..
  let D := fun i : Fin m => C (σ i.succ)
  have tail i : σ (Fin.succ i) ≠ j := sz ▸ (σ.injective.ne (Fin.succ_ne_zero i))
  have co : C ∘ σ = Fin.cons (C j) D := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [sz,Function.comp_def]
    · rfl
  have fo : F ∘ σ = Fin.cons (F j) D := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [sz,Function.comp_def]
    · exact (equal _ (tail _)).symm
  exact ⟨σ,C j,F j,D,p,co,fo,poly j,polF,fun i => poly _,ref j,refF,fun i => ref _,
    sub,survive,co ▸ perm_critical crit σ⟩

private def finiteHullBody {d : ℕ} (G : Set (Space d)) (finite : G.Finite) (ne : G.Nonempty) : Body d :=
  ⟨convexHull ℝ G,convex_convexHull _ _,finite.isCompact_convexHull ℝ,convexHull_nonempty_iff.mpr ne⟩

/-- Every nested pair with critical smaller tuple admits a path on a single
near-spherical simple frame. The frame can simultaneously accommodate
another finite family of polytopal test bodies. -/
theorem exists_nested_vertex_deletion_path {m : ℕ} {J : Type*} [Fintype J]
    (P Q : Fin (m+1) → Body (m+3)) (pP : ∀ i, IsPolytope (P i)) (pQ : ∀ i, IsPolytope (Q i))
    (sub : ∀ i, (Q i : Set (Space (m+3))) ⊆ (P i : Set (Space (m+3)))) (critical : CriticalCollection Q)
    (test : J → Body (m+3)) (pt : ∀ i, IsPolytope (test i)) {t : ℝ} (ht : 0 < t) :
    ∃ (ι : Type) (ft : Fintype ι) (de : DecidableEq ι) (A : @SimpleFacetChart (m+3) ι ft de),
      Relation.ReflTransGen A.IsVertexDeletion P Q ∧
      (∀ j, faceRefines A.body (test j)) ∧
      (∀ i, faceRefines A.body (P i) ∧ faceRefines A.body (Q i)) ∧
      ∀ u : Sphere (m+3), 1 ≤ h A.body u.val ∧ h A.body u.val ≤ 1+t := by
  classical
  choose G gfin gpr using pQ
  choose H hfin hpr using pP
  let V := (j : Fin (m+1)) × (H j)
  letI (j : Fin (m+1)) : Fintype (H j) := (hfin j).fintype
  letI : Fintype V := inferInstanceAs (Fintype ((j : Fin (m+1)) × (H j)))
  let extra (s : Finset V) (j : Fin (m+1)) : Set (Space (m+3)) :=
    {x | ∃ v ∈ s, v.1 = j ∧ v.2.val = x}
  have ef (s j) : (extra s j).Finite := by
    apply (((s.finite_toSet).image (fun v : V => v.2.val))).subset
    rintro x ⟨v,hv,_,rfl⟩
    exact ⟨v,hv,rfl⟩
  have gn (j) : (G j).Nonempty :=
    convexHull_nonempty_iff.mp ((gpr j) ▸ (Q j).nonempty)
  let Y (s : Finset V) (j : Fin (m+1)) : Body (m+3) := finiteHullBody
    (G j ∪ extra s j) ((gfin j).union (ef s j)) ((gn j).mono subset_union_left)
  have present (s j) : (Y s j : Set (Space (m+3))) = convexHull ℝ (G j ∪ extra s j) := rfl
  have poly (s j) : IsPolytope (Y s j) := ⟨_,(gfin j).union (ef s j),present s j⟩
  have low (s j) : (Q j : Set (Space (m+3))) ⊆ (Y s j : Set (Space (m+3))) := by
    rw [gpr,present]
    exact convexHull_mono subset_union_left
  have empty : Y ∅ = Q := by
    funext j
    apply SetLike.coe_injective
    rw [present,gpr]
    congr 1
    have e : extra ∅ j = ∅ := by ext x; simp [extra]
    rw [e,union_empty]
  have full : Y Finset.univ = P := by
    funext j
    apply SetLike.coe_injective
    rw [present]
    apply Set.Subset.antisymm
    · apply convexHull_min _ (P j).convex
      refine union_subset ?_ ?_
      · exact (subset_convexHull ℝ (G j)).trans ((gpr j) ▸ sub j)
      · rintro x ⟨⟨i,v⟩,_,rfl,rfl⟩
        rw [hpr]
        exact subset_convexHull ℝ _ v.property
    · rw [hpr]
      apply convexHull_mono
      intro x hx
      exact Or.inr ⟨⟨j,⟨x,hx⟩⟩,Finset.mem_univ _,rfl,rfl⟩
  let devices : (Finset V × Fin (m+1)) ⊕ J → Body (m+3) := Sum.elim (fun v => Y v.1 v.2) test
  have pdev (z) : IsPolytope (devices z) := by
    cases z with
    | inl v => exact poly v.1 v.2
    | inr j => exact pt j
  obtain ⟨I,ft,de,A,frame,shell⟩ := exists_simple_frame_near_ball devices pdev ht
  have ref (s j) : faceRefines A.body (Y s j) := frame (.inl (s,j))
  have path (s : Finset V) : Relation.ReflTransGen A.IsVertexDeletion (Y s) (Y ∅) := by
    induction s using Finset.induction_on with
    | empty => exact .refl
    | insert v s _ ih =>
      apply ih.head
      have more i : extra s i ⊆ extra (insert v s) i := by
        rintro x ⟨w,hw,hj,rfl⟩
        exact ⟨w,Finset.mem_insert_of_mem hw,hj,rfl⟩
      apply coordinate_deletion A _ _ v.1 v.2.val
        (critical_of_enlargement critical (low _)) (poly _) (poly s _) (ref _) (ref s _)
      · intro i hi
        apply SetLike.coe_injective
        rw [present,present]
        congr 2
        apply Set.Subset.antisymm _ (more i)
        rintro x ⟨w,hw,hwj,rfl⟩
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact False.elim (hi hwj.symm)
        · exact ⟨w,hw',hwj,rfl⟩
      · rw [present,present]
        exact convexHull_mono (union_subset_union_right _ (more _))
      · intro x hx ne
        rw [present] at hx
        apply subset_convexHull ℝ _
        rcases extremePoints_convexHull_subset hx with hx | ⟨w,hw,hj,rfl⟩
        · exact Or.inl hx
        · rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact False.elim (ne rfl)
          · exact Or.inr ⟨w,hw',hj,rfl⟩
  exact ⟨I,ft,de,A,full ▸ empty ▸ path Finset.univ,fun j => frame (.inr j),
    fun i => ⟨full ▸ ref Finset.univ i,empty ▸ ref ∅ i⟩,shell⟩

end AFEquality.FacetMatrix
