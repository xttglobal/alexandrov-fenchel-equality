/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SupercriticalProjection

/-! Generic projection of a critical polytopal reference family. All rank
statements hold for arbitrary compact convex bodies. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory Filter
variable {n k m : ℕ}

def GenericForTail (H : Body n) (D : Fin k → Body n) (u : Space n) : Prop :=
  ∀ I : Finset (Fin k), u ∈ collectionSpan D I → (affineSpan ℝ (H : Set (Space n))).direction ≤ collectionSpan D I

theorem ae_generic_for_tail (H : Body n) (D : Fin k → Body n) :
    let S := (affineSpan ℝ (H : Set (Space n))).direction
    ∀ᵐ v : Metric.sphere (0:S) 1 ∂(volume : Measure S).toSphere, GenericForTail H D (v.val : Space n) := by
  classical
  let S := (affineSpan ℝ (H : Set (Space n))).direction
  apply ae_all_iff.mpr
  intro I
  by_cases le : S ≤ collectionSpan D I
  · exact Eventually.of_forall (fun _ _ => le)
  · let J := (collectionSpan D I).comap S.subtype
    have proper : J ≠ ⊤ := fun h => le (fun x hx => show (⟨x,hx⟩ : S) ∈ J by rw [h]; trivial)
    filter_upwards [sphere_avoids_submodule (volume : Measure S) J proper] with w avoid mem
    exact (avoid mem).elim

private theorem critical_insert_span (H : Body n) (D : Fin k → Body n) (I : Finset (Fin k)) :
    collectionSpan (Fin.cons H D) (insert 0 (I.map (Fin.succEmb k))) =
      (affineSpan ℝ (H : Set (Space n))).direction ⊔ collectionSpan D I := by
  rw [collectionSpan,Finset.sup_insert,← collectionSpan,collectionSpan_cons_tail]
  rfl

private theorem insert_count (I : Finset (Fin k)) :
    (insert (0 : Fin (k+1)) (I.map (Fin.succEmb k))).card = I.card+1 := by
  rw [Finset.card_insert_of_notMem (by simp),Finset.card_map]

theorem CriticalCollection.rank_when_head_contained {H : Body n} {D : Fin k → Body n}
    (crit : CriticalCollection (Fin.cons H D)) (I : Finset (Fin k))
    (le : (affineSpan ℝ (H : Set (Space n))).direction ≤ collectionSpan D I) :
    I.card+2 ≤ collectionRank D I := by
  have b := crit (insert 0 (I.map (Fin.succEmb k))) (Finset.insert_nonempty ..)
  rw [insert_count,collectionRank,critical_insert_span,sup_eq_right.mpr le] at b
  exact b

theorem CriticalCollection.generic_project_tail {H : Body (n+1)} {D : Fin k → Body (n+1)}
    (crit : CriticalCollection (Fin.cons H D)) (u : Sphere (n+1)) (good : GenericForTail H D u.val) :
    CriticalCollection (fun j => linearImage (tangentCoordinates u) (D j)) := by
  intro I hi
  have raw := crit (I.map (Fin.succEmb k)) hi.map
  rw [Finset.card_map,collectionRank,collectionSpan_cons_tail] at raw
  rw [collectionRank,← collectionSpan_linearImage]
  have dim := projected_rank_loss u (collectionSpan D I)
  by_cases mem : u.val ∈ collectionSpan D I
  · have b := crit.rank_when_head_contained I (good I mem)
    change I.card+2 ≤ Module.finrank ℝ (collectionSpan D I) at b
    rw [if_pos mem] at dim
    omega
  · rw [if_neg mem] at dim
    omega

/-- A nonempty critical set downstairs is either an old critical set, or
becomes one after adjoining the deleted reference. Conversely the old
critical sets of either kind, after deletion, remain critical downstairs. -/
theorem CriticalCollection.projected_tight_iff {H : Body (n+1)} {D : Fin k → Body (n+1)}
    (crit : CriticalCollection (Fin.cons H D)) (u : Sphere (n+1))
    (hu : u.val ∈ (affineSpan ℝ (H : Set (Space (n+1)))).direction) (good : GenericForTail H D u.val)
    (I : Finset (Fin k)) (hi : I.Nonempty) :
    collectionRank (fun j => linearImage (tangentCoordinates u) (D j)) I = I.card+1 ↔
      collectionRank (Fin.cons H D) (I.map (Fin.succEmb k)) = I.card+1 ∨
      collectionRank (Fin.cons H D) (insert 0 (I.map (Fin.succEmb k))) = I.card+2 := by
  let S := (affineSpan ℝ (H : Set (Space (n+1)))).direction
  let W := collectionSpan D I
  rw [collectionRank,← collectionSpan_linearImage,collectionRank,collectionSpan_cons_tail,
    collectionRank,critical_insert_span]
  have loss := projected_rank_loss u W
  have lo := crit (I.map (Fin.succEmb k)) hi.map
  rw [Finset.card_map,collectionRank,collectionSpan_cons_tail] at lo
  change I.card+1 ≤ Module.finrank ℝ W at lo
  change Module.finrank ℝ (W.map (tangentCoordinates u)) = I.card+1 ↔
    Module.finrank ℝ W = I.card+1 ∨ Module.finrank ℝ (S ⊔ W : Submodule ℝ (Space (n+1))) = I.card+2
  by_cases h : u.val ∈ W
  · have le : S ≤ W := good I h
    rw [if_pos h] at loss
    rw [sup_eq_right.mpr le]
    have raw := crit.rank_when_head_contained I le
    change I.card+2 ≤ Module.finrank ℝ W at raw
    omega
  · rw [if_neg h,add_zero] at loss
    have strict : W < S ⊔ W := lt_of_le_of_ne le_sup_right (fun eq =>
      h (eq ▸ ((le_sup_left : S ≤ S ⊔ W) hu)))
    have dim := Submodule.finrank_lt_finrank_of_lt strict
    omega

end AFEquality
