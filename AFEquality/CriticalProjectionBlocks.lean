/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CriticalProjectionStructure

/-! Generic hyperplane projection preserves the maximal critical blocks
exactly, with the distinguished index removed. -/

noncomputable section
namespace AFEquality
open Set
variable {k n : ℕ}

def dropHeadIndices (I : Finset (Fin (k+1))) : Finset (Fin k) :=
  Finset.univ.filter fun i => i.succ ∈ I

@[simp] theorem mem_dropHeadIndices {I : Finset (Fin (k+1))} {j : Fin k} :
    j ∈ dropHeadIndices I ↔ j.succ ∈ I := by simp [dropHeadIndices]

private theorem restore_indices (I : Finset (Fin (k+1))) :
    I = (dropHeadIndices I).map (Fin.succEmb k) ∨ I = insert 0 ((dropHeadIndices I).map (Fin.succEmb k)) := by
  by_cases hz : 0 ∈ I
  · right
    ext i
    cases i using Fin.cases <;> simp [hz,dropHeadIndices]
  · left
    ext i
    cases i using Fin.cases <;> simp [hz,dropHeadIndices]

private theorem drop_map (J : Finset (Fin k)) : dropHeadIndices (J.map (Fin.succEmb k)) = J := by
  ext j
  simp [dropHeadIndices]

private theorem drop_insert (J : Finset (Fin k)) :
    dropHeadIndices (insert 0 (J.map (Fin.succEmb k))) = J := by
  ext j
  simp [dropHeadIndices]

private theorem drop_mono {I J : Finset (Fin (k+1))} (le : I ⊆ J) : dropHeadIndices I ⊆ dropHeadIndices J :=
  fun _ hi => mem_dropHeadIndices.mpr (le (mem_dropHeadIndices.mp hi))

private theorem upper_tight_of_lower {H : Body (n+1)} {D : Fin k → Body (n+1)}
    (crit : CriticalCollection (Fin.cons H D)) (u : Sphere (n+1))
    (hu : u.val ∈ (affineSpan ℝ (H : Set (Space (n+1)))).direction) (good : GenericForTail H D u.val)
    (I : Finset (Fin k)) (hi : I.Nonempty)
    (tight : collectionRank (fun j => linearImage (tangentCoordinates u) (D j)) I = I.card+1) :
    ∃ J : Finset (Fin (k+1)), dropHeadIndices J = I ∧ J.Nonempty ∧ collectionRank (Fin.cons H D) J = J.card+1 := by
  rcases (crit.projected_tight_iff u hu good I hi).mp tight with small|large
  · exact ⟨_,drop_map I,hi.map,by rwa [Finset.card_map]⟩
  · refine ⟨_,drop_insert I,Finset.insert_nonempty ..,?_⟩
    rw [Finset.card_insert_of_notMem (by simp),Finset.card_map]
    exact large

private theorem lower_tight_of_upper {H : Body (n+1)} {D : Fin k → Body (n+1)}
    (crit : CriticalCollection (Fin.cons H D)) (u : Sphere (n+1))
    (hu : u.val ∈ (affineSpan ℝ (H : Set (Space (n+1)))).direction) (good : GenericForTail H D u.val)
    (J : Finset (Fin (k+1))) (tight : collectionRank (Fin.cons H D) J = J.card+1)
    (hi : (dropHeadIndices J).Nonempty) :
    collectionRank (fun j => linearImage (tangentCoordinates u) (D j)) (dropHeadIndices J) =
      (dropHeadIndices J).card+1 := by
  apply (crit.projected_tight_iff u hu good _ hi).mpr
  rcases restore_indices J with small|large
  · left
    calc _ = collectionRank (Fin.cons H D) J := congrArg _ small.symm
         _ = _ := tight.trans (by conv_lhs => rw [small,Finset.card_map])
  · right
    calc _ = collectionRank (Fin.cons H D) J := congrArg _ large.symm
         _ = _ := tight.trans (by conv_lhs => rw [large,Finset.card_insert_of_notMem (by simp),Finset.card_map])

/-- The maximal blocks of the projected family are precisely the
nonempty traces of upper maximal blocks. -/
theorem CriticalCollection.maximal_projected_iff {H : Body (n+1)} {D : Fin k → Body (n+1)}
    (crit : CriticalCollection (Fin.cons H D)) (u : Sphere (n+1))
    (hu : u.val ∈ (affineSpan ℝ (H : Set (Space (n+1)))).direction) (good : GenericForTail H D u.val)
    (I : Finset (Fin k)) :
    MaximalCriticalSet (fun j => linearImage (tangentCoordinates u) (D j)) I ↔
      I.Nonempty ∧ ∃ J, MaximalCriticalSet (Fin.cons H D) J ∧ dropHeadIndices J = I := by
  constructor
  · intro hI
    obtain ⟨J,eq,non,top⟩ := upper_tight_of_lower crit u hu good I hI.1 hI.2.1
    obtain ⟨K,le,hK⟩ := exists_maximalCriticalSet non top
    have sub : I ⊆ dropHeadIndices K := by rw [← eq]; exact drop_mono le
    have tight := lower_tight_of_upper crit u hu good K hK.2.1 (hI.1.mono sub)
    exact ⟨hI.1,K,hK,hI.2.2 _ sub tight⟩
  · rintro ⟨non,J,hJ,eq⟩
    have nj : (dropHeadIndices J).Nonempty := by rwa [eq]
    have tight := lower_tight_of_upper crit u hu good J hJ.2.1 nj
    rw [eq] at tight
    refine ⟨non,tight,?_⟩
    intro K sub hK
    obtain ⟨L,eqL,nL,tL⟩ := upper_tight_of_lower crit u hu good K (non.mono sub) hK
    obtain ⟨M,le,hM⟩ := exists_maximalCriticalSet nL tL
    have cross : (J ∩ M).Nonempty := by
      obtain ⟨x,hx⟩ := non
      have inJ : x ∈ dropHeadIndices J := by rwa [eq]
      have inL : x ∈ dropHeadIndices L := by rw [eqL]; exact sub hx
      exact ⟨x.succ,Finset.mem_inter.mpr ⟨mem_dropHeadIndices.mp inJ,le (mem_dropHeadIndices.mp inL)⟩⟩
    have equal : J = M := by
      by_contra ne
      exact (Finset.not_disjoint_iff_nonempty_inter.mpr cross) (maximalCriticalSets_disjoint crit hJ hM ne)
    have inc := drop_mono le
    rw [eqL,← equal,eq] at inc
    exact Finset.Subset.antisymm inc sub

/-- A surviving maximal block disjoint from the distinguished slot
projects injectively. -/
theorem CriticalCollection.tangent_injective_on_other_block {H : Body (n+1)} {D : Fin k → Body (n+1)}
    (crit : CriticalCollection (Fin.cons H D)) (u : Sphere (n+1)) (good : GenericForTail H D u.val)
    (I : Finset (Fin k)) (tight : collectionRank (Fin.cons H D) (I.map (Fin.succEmb k)) = I.card+1) :
    Function.Injective ((tangentCoordinates u).domRestrict (collectionSpan D I)) := by
  have outside : u.val ∉ collectionSpan D I := by
    intro mem
    have b := crit.rank_when_head_contained I (good I mem)
    rw [collectionRank,collectionSpan_cons_tail] at tight
    change I.card+2 ≤ Module.finrank ℝ (collectionSpan D I) at b
    omega
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro x hx
  have k : x.val ∈ (tangentCoordinates u).ker := hx
  rw [tangentCoordinates_ker] at k
  obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp k
  have zero : a = 0 := by
    by_contra ne
    exact outside ((Submodule.smul_mem_iff _ ne).mp (eq ▸ x.property))
  exact Subtype.ext (by simpa [zero] using eq.symm)

end AFEquality
