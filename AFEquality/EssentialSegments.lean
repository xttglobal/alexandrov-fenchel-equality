/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CriticalCollections
import AFEquality.IndependentRepresentatives
import AFEquality.SegmentVolumes

noncomputable section
namespace AFEquality
open Set
open scoped Pointwise

/-- The dimension condition on every subfamily is enough to choose
segments of the input bodies with linearly independent displacement vectors. -/
theorem independent_segments_of_essential {n k : ℕ} (D : Fin k → Body n)
    (h : EssentialCollection D) :
    ∃ a b : Fin k → Space n, (∀ i, a i ∈ D i ∧ b i ∈ D i) ∧
      LinearIndependent ℝ (fun i => b i - a i) := by
  let A (i : Fin k) := (D i : Set (Space n)) -ᵥ (D i : Set (Space n))
  have rank_bound (I : Finset (Fin k)) :
      I.card ≤ Module.finrank ℝ (I.sup (fun i => Submodule.span ℝ (A i)) : Submodule ℝ (Space n)) := by
    have he : collectionSpan D I = I.sup (fun i => Submodule.span ℝ (A i)) :=
      Finset.sup_congr rfl (fun i _ => direction_affineSpan ℝ (D i : Set (Space n)))
    exact (h I).trans_eq (congrArg (fun M : Submodule ℝ (Space n) => Module.finrank ℝ M) he)
  obtain ⟨u,hu,hind⟩ := exists_independent_representatives A rank_bound
  have pairs (i : Fin k) : ∃ x ∈ D i, ∃ y ∈ D i, x-y = u i := hu i
  choose b hb a ha he using pairs
  exact ⟨a,b,fun i => ⟨ha i,hb i⟩,(funext he).symm ▸ hind⟩

/-- Every essential tuple contains a tuple of strictly positive mixed volume
in which each body is a segment. -/
theorem positive_segments_of_essential {n : ℕ} (D : Fin n → Body n) (h : EssentialCollection D) :
    ∃ a b : Fin n → Space n, (∀ i, (segmentBody (a i) (b i) : Set (Space n)) ⊆ D i) ∧
      0 < mixedVolume (fun i => segmentBody (a i) (b i)) := by
  obtain ⟨a,b,hab,hi⟩ := independent_segments_of_essential D h
  exact ⟨a,b,fun i => (D i).convex.segment_subset (hab i).1 (hab i).2,mixedVolume_segments_pos a b hi⟩

end AFEquality
