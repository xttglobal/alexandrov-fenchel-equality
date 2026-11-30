/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.IndexedResidual

/-! Partially circumscribed block tuples used in the finite replacement
induction. All of their maximal sets and coordinate spaces are fixed. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set Filter MeasureTheory
open scoped Topology
variable {k : ℕ}

abbrev BlockBodies (C : Fin k → Body (k+2)) := (I : BlockIndex C) → Body (I.val.card+1)

def InteriorBlockBodies {C : Fin k → Body (k+2)} (M : BlockBodies C) : Prop :=
  ∀ I, (0 : Space (I.val.card+1)) ∈ interior (M I : Set _)

theorem tupleNormalization_pos (C : Fin k → Body (k+2)) (hc : CriticalCollection C)
    (M : BlockBodies C) (full : InteriorBlockBodies M) (I : BlockIndex C) :
    0 < selectedNormalization C I (blockTuple C M) :=
  positive_full_blockNormalization C hc I M (fun J => ⟨0,full J⟩)

def partialBlockBodies {C : Fin k → Body (k+2)} (M Q : BlockBodies C) (W : Finset (BlockIndex C)) : BlockBodies C :=
  fun I => if I ∈ W then Q I else M I

@[simp] theorem partialBlockBodies_empty {C : Fin k → Body (k+2)} (M Q : BlockBodies C) :
    partialBlockBodies M Q ∅=M := by funext I; simp [partialBlockBodies]

@[simp] theorem partialBlockBodies_univ {C : Fin k → Body (k+2)} (M Q : BlockBodies C) :
    partialBlockBodies M Q Finset.univ=Q := by funext I; simp [partialBlockBodies]

theorem partialBlockBodies_insert {C : Fin k → Body (k+2)} (M Q : BlockBodies C) (W : Finset (BlockIndex C)) (I : BlockIndex C) :
    partialBlockBodies M Q (insert I W)=Function.update (partialBlockBodies M Q W) I (Q I) := by
  classical
  funext J
  by_cases eq : J=I
  · subst J
    simp [partialBlockBodies]
  · simp [partialBlockBodies,eq]

theorem partialBlockBodies_interior {C : Fin k → Body (k+2)} (M Q : BlockBodies C) (mfull : InteriorBlockBodies M)
    (qfull : InteriorBlockBodies Q) (W : Finset (BlockIndex C)) : InteriorBlockBodies (partialBlockBodies M Q W) := by
  intro I
  by_cases h : I ∈ W
  · simpa only [partialBlockBodies,if_pos h] using qfull I
  · simpa only [partialBlockBodies,if_neg h] using mfull I

theorem tendsto_partialBlockBodies {C : Fin k → Body (k+2)} (M : BlockBodies C) (Q : ℕ → BlockBodies C)
    (lim : Tendsto Q atTop (𝓝 M)) (W : Finset (BlockIndex C)) :
    Tendsto (fun j => partialBlockBodies M (Q j) W) atTop (𝓝 M) := by
  apply tendsto_pi_nhds.mpr
  intro I
  by_cases h : I ∈ W
  · simpa only [partialBlockBodies,if_pos h] using tendsto_pi_nhds.mp lim I
  · simpa only [partialBlockBodies,if_neg h] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => M I) atTop (𝓝 (M I)))

end AFEquality.SubspaceProduct
