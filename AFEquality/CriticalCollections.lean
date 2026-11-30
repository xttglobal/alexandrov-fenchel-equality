/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BallDirections
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Data.Finset.Max

/-! The submodular rank structure of critical and subcritical reference tuples. -/

noncomputable section
namespace AFEquality
open Set
variable {n k : ℕ}

/-- The sum of the direction spaces of the affine hulls of the selected bodies. -/
def collectionSpan (C : Fin k → Body n) (I : Finset (Fin k)) : Submodule ℝ (Space n) :=
  I.sup (fun i => (affineSpan ℝ (C i : Set (Space n))).direction)

def collectionRank (C : Fin k → Body n) (I : Finset (Fin k)) :=
  Module.finrank ℝ (collectionSpan C I)

theorem collectionRank_empty (C : Fin k → Body n) : collectionRank C ∅ = 0 := by
  have hs : collectionSpan C ∅ = ⊥ := Finset.sup_empty
  exact (congrArg (fun S : Submodule ℝ (Space n) => Module.finrank ℝ S) hs).trans (by simp)

theorem collectionRank_singleton (C : Fin k → Body n) (i : Fin k) :
    collectionRank C {i} = Module.finrank ℝ (affineSpan ℝ (C i : Set (Space n))).direction := by
  have hs : collectionSpan C {i} = (affineSpan ℝ (C i : Set (Space n))).direction := Finset.sup_singleton
  exact congrArg (fun S : Submodule ℝ (Space n) => Module.finrank ℝ S) hs

def EssentialCollection (C : Fin k → Body n) : Prop := ∀ I, I.card ≤ collectionRank C I

def CriticalCollection (C : Fin k → Body n) : Prop :=
  ∀ I : Finset (Fin k), I.Nonempty → I.card + 1 ≤ collectionRank C I

def MaximalCriticalSet (C : Fin k → Body n) (I : Finset (Fin k)) : Prop :=
  I.Nonempty ∧ collectionRank C I = I.card+1 ∧
    ∀ J, I ⊆ J → collectionRank C J = J.card+1 → J = I

theorem collectionSpan_mono (C : Fin k → Body n) {I J : Finset (Fin k)} (h : I ⊆ J) :
    collectionSpan C I ≤ collectionSpan C J := Finset.sup_mono h

@[simp] theorem collectionSpan_union (C : Fin k → Body n) (I J : Finset (Fin k)) :
    collectionSpan C (I∪J) = collectionSpan C I ⊔ collectionSpan C J := Finset.sup_union

theorem collectionRank_submodular (C : Fin k → Body n) (I J : Finset (Fin k)) :
    collectionRank C (I∪J) + collectionRank C (I∩J) ≤ collectionRank C I + collectionRank C J := by
  have hle : collectionSpan C (I∩J) ≤ collectionSpan C I ⊓ collectionSpan C J :=
    le_inf (collectionSpan_mono C Finset.inter_subset_left) (collectionSpan_mono C Finset.inter_subset_right)
  unfold collectionRank
  rw [collectionSpan_union,← Submodule.finrank_sup_add_finrank_inf_eq (collectionSpan C I) (collectionSpan C J)]
  exact Nat.add_le_add_left (Submodule.finrank_mono hle) _

/-- Intersecting critical sets unite to a critical set. Consequently distinct maximal
critical sets are disjoint. -/
theorem critical_union_of_inter {C : Fin k → Body n} (hc : CriticalCollection C)
    {I J : Finset (Fin k)} (hI : collectionRank C I = I.card+1)
    (hJ : collectionRank C J = J.card+1) (hi : (I∩J).Nonempty) :
    collectionRank C (I∪J) = (I∪J).card+1 := by
  have a := hc _ hi
  have b := hc (I∪J) (hi.mono ((show I∩J ⊆ I from Finset.inter_subset_left).trans Finset.subset_union_left))
  have c := collectionRank_submodular C I J
  have := Finset.card_union_add_card_inter I J
  omega

theorem maximalCriticalSets_disjoint {C : Fin k → Body n} (hc : CriticalCollection C)
    {I J : Finset (Fin k)} (hI : MaximalCriticalSet C I) (hJ : MaximalCriticalSet C J)
    (hne : I ≠ J) : Disjoint I J := by
  by_contra hd
  have h := critical_union_of_inter hc hI.2.1 hJ.2.1 (Finset.not_disjoint_iff_nonempty_inter.mp hd)
  exact hne ((hI.2.2 _ Finset.subset_union_left h).symm.trans (hJ.2.2 _ Finset.subset_union_right h))

theorem exists_maximalCriticalSet {C : Fin k → Body n} {I : Finset (Fin k)} (hi : I.Nonempty)
    (hr : collectionRank C I = I.card+1) : ∃ J, I ⊆ J ∧ MaximalCriticalSet C J := by
  classical
  let S := Finset.univ.filter (fun J : Finset (Fin k) => I ⊆ J ∧ collectionRank C J = J.card+1)
  have mem (J : Finset (Fin k)) : J ∈ S ↔ I ⊆ J ∧ collectionRank C J = J.card+1 := by simp [S]
  obtain ⟨J,hJ,hmax⟩ := S.exists_max_image Finset.card ⟨I,(mem I).mpr ⟨by rfl,hr⟩⟩
  obtain ⟨hIJ,he⟩ := (mem J).mp hJ
  refine ⟨J,hIJ,hi.mono hIJ,he,fun A hJA hA => ?_⟩
  exact (Finset.eq_of_subset_of_card_le hJA (hmax A ((mem A).mpr ⟨hIJ.trans hJA,hA⟩))).symm

/-- A free slot in a critical tuple spans at least three dimensions. If one exists,
the whole collection spans the ambient space. -/
theorem free_slot_span {C : Fin k → Body (k+2)} (hc : CriticalCollection C) (i : Fin k)
    (hf : ∀ J, MaximalCriticalSet C J → i ∉ J) :
    3 ≤ Module.finrank ℝ (affineSpan ℝ (C i : Set (Space (k+2)))).direction ∧ collectionSpan C Finset.univ = ⊤ := by
  have miss {J : Finset (Fin k)} (hi : i ∈ J) : collectionRank C J ≠ J.card+1 := by
    intro he
    obtain ⟨A,hA,ha⟩ := exists_maximalCriticalSet ⟨i,hi⟩ he
    exact hf A ha (hA hi)
  constructor
  · have a := hc _ (Finset.singleton_nonempty i)
    have b := miss (Finset.mem_singleton_self i)
    rw [collectionRank_singleton] at a b
    simp only [Finset.card_singleton] at a b
    omega
  · apply Submodule.eq_top_of_finrank_eq
    have a := hc _ ⟨i,Finset.mem_univ i⟩
    have b := miss (Finset.mem_univ i)
    have upper := (collectionSpan C Finset.univ).finrank_le
    simp only [Finset.card_univ,Fintype.card_fin,collectionRank] at a b
    simp only [finrank_euclideanSpace,Fintype.card_fin] at upper ⊢
    omega

/-- For an essential tuple there is one largest subfamily whose rank equals its size.
After removing it, every nonempty disjoint set has at least one extra dimension in
the orthogonal complement. The empty witness is included. -/
theorem exists_maximal_rank_equal {C : Fin k → Body n} (hc : EssentialCollection C) :
    ∃ η : Finset (Fin k), collectionRank C η = η.card ∧
      (∀ J, collectionRank C J = J.card → J ⊆ η) ∧
      ∀ J : Finset (Fin k), J.Nonempty → Disjoint η J →
        J.card+1 ≤ Module.finrank ℝ ((collectionSpan C η)ᗮ ⊓ collectionSpan C (η∪J) : Submodule ℝ (Space n)) := by
  classical
  let S := Finset.univ.filter (fun I : Finset (Fin k) => collectionRank C I = I.card)
  have mem (I : Finset (Fin k)) : I ∈ S ↔ collectionRank C I = I.card := by simp [S]
  obtain ⟨η,hη,hmax⟩ := S.exists_max_image Finset.card
    ⟨∅,(mem _).mpr (by rw [collectionRank_empty,Finset.card_empty])⟩
  have hη' := (mem _).mp hη
  have maximal (J : Finset (Fin k)) (hJ : collectionRank C J = J.card) : J ⊆ η := by
    have a := collectionRank_submodular C η J
    have b := hc (η∩J)
    have c := hc (η∪J)
    have d := Finset.card_union_add_card_inter η J
    have he : collectionRank C (η∪J) = (η∪J).card := by omega
    have eq := Finset.eq_of_subset_of_card_le Finset.subset_union_left (hmax _ ((mem _).mpr he))
    simpa only [← eq] using (Finset.subset_union_right (s₁ := η) (s₂ := J))
  refine ⟨η,hη',maximal,?_⟩
  intro J hJ hd
  have hj : ¬ J ⊆ η := by
    obtain ⟨i,hi⟩ := hJ
    exact fun h => Finset.disjoint_left.mp hd (h hi) hi
  have he : collectionRank C (η∪J) ≠ (η∪J).card := fun e => hj (Finset.subset_union_right.trans (maximal _ e))
  have hdim := Submodule.finrank_add_inf_finrank_orthogonal
    (collectionSpan_mono C (Finset.subset_union_left (s₁ := η) (s₂ := J)))
  have lower := hc (η∪J)
  rw [Finset.card_union_of_disjoint hd] at he lower
  unfold collectionRank at hη' he lower
  omega

end AFEquality
