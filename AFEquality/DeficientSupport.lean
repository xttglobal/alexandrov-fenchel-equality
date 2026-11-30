/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.EssentialCriterion
import AFEquality.PolytopeDirections
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Data.Finset.Preimage

noncomputable section
open Set MeasureTheory
namespace AFEquality

private theorem collectionSpan_cons_map_succ {m n : ℕ} (K : Body n)
    (C : Fin m → Body n) (I : Finset (Fin m)) :
    collectionSpan (Fin.cons K C) (I.map (Fin.succEmb m)) = collectionSpan C I := by
  unfold collectionSpan
  rw [Finset.sup_map]
  rfl

private theorem collectionRank_cons_map_succ {m n : ℕ} (K : Body n)
    (C : Fin m → Body n) (I : Finset (Fin m)) :
    collectionRank (Fin.cons K C) (I.map (Fin.succEmb m)) = collectionRank C I :=
  congrArg (fun S : Submodule ℝ (Space n) => Module.finrank ℝ S)
    (collectionSpan_cons_map_succ K C I)

/-- Adding a test in the first slot preserves the rank and cardinality of a
subcollection of the original reference bodies. -/
theorem essentialCollection_tail {m n : ℕ} (K : Body n) (C : Fin m → Body n)
    (h : EssentialCollection (Fin.cons K C)) : EssentialCollection C := by
  intro I
  have hh := h (I.map (Fin.succEmb m))
  rwa [Finset.card_map, collectionRank_cons_map_succ K C I] at hh

/-- Filling a free slot with a full-dimensional body preserves essentiality. -/
theorem essentialCollection_cons_full_iff {m n : ℕ} (hm : m+1 ≤ n) (K : Body n)
    (full : (interior (K : Set (Space n))).Nonempty) (C : Fin m → Body n) :
    EssentialCollection (Fin.cons K C) ↔ EssentialCollection C := by
  classical
  refine ⟨essentialCollection_tail K C, fun h I => ?_⟩
  by_cases hz : 0 ∈ I
  · have aff : affineSpan ℝ (K : Set (Space n)) = ⊤ :=
      top_unique ((isOpen_interior.affineSpan_eq_top full).symm.trans_le
        (affineSpan_mono ℝ interior_subset))
    have fullSpan : collectionSpan (Fin.cons K C) I = ⊤ := by
      let F : Fin (m+1) → Body n := Fin.cons K C
      change I.sup (fun i => (affineSpan ℝ (F i : Set (Space n))).direction) = ⊤
      apply top_unique
      calc
        ⊤ = (affineSpan ℝ (F 0 : Set (Space n))).direction := by
          change ⊤ = (affineSpan ℝ (K : Set (Space n))).direction
          rw [aff,AffineSubspace.direction_top]
        _ ≤ _ := Finset.le_sup (f := fun i => (affineSpan ℝ (F i : Set (Space n))).direction) hz
    have fullRank : collectionRank (Fin.cons K C) I = n := calc
      _ = Module.finrank ℝ (⊤ : Submodule ℝ (Space n)) :=
        congrArg (fun S : Submodule ℝ (Space n) => Module.finrank ℝ S) fullSpan
      _ = n := by simp [Space]
    rw [fullRank]
    exact (I.card_le_univ.trans_eq (Fintype.card_fin (m+1))).trans hm
  · have incl : I ⊆ Finset.univ.map (Fin.succEmb m) := by
      intro i hi
      obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (fun hzero => hz (hzero ▸ hi))
      exact Finset.mem_map.mpr ⟨j,Finset.mem_univ j,rfl⟩
    obtain ⟨J,_,rfl⟩ := Finset.subset_map_iff.mp incl
    rw [Finset.card_map, collectionRank_cons_map_succ K C J]
    exact h J

/-- A deficient reference subfamily annihilates every test pairing, without
regularity or polytopality hypotheses. -/
theorem mixedAreaMeasure_zero_of_not_essential {m : ℕ} (C : Fin m → Body (m+1))
    (h : ¬ EssentialCollection C) : IsMixedAreaMeasure C 0 := by
  refine ⟨inferInstance, fun K => ?_⟩
  obtain ⟨μ,area⟩ := (existsUnique_mixedAreaMeasure m C).exists
  have nonneg := mixedVolume_nonneg_of_area area K
  have van : mixedVolume (Fin.cons K C) = 0 := by
    apply le_antisymm _ nonneg
    apply le_of_not_gt
    exact fun hp => h (essentialCollection_tail K C (essentialCollection_of_mixedVolume_pos _ hp))
  simp [van]

/-- The representing measure has nonempty support exactly when its
reference bodies admit independent directions. Testing against the unit ball
detects its full mass. -/
theorem mixedArea_support_nonempty_iff_essential {m : ℕ} (C : Fin m → Body (m+1))
    {μ : Measure (Sphere (m+1))} (area : IsMixedAreaMeasure C μ) :
    μ.support.Nonempty ↔ EssentialCollection C := by
  rw [Measure.nonempty_support_iff]
  constructor
  · intro h
    by_contra hc
    exact h (area.unique (mixedAreaMeasure_zero_of_not_essential C hc))
  · intro hc hzero
    have full : (interior (ballBody (m+1) : Set (Space (m+1)))).Nonempty :=
      ⟨0, (Metric.isOpen_ball.subset_interior_iff.mpr Metric.ball_subset_closedBall)
        (Metric.mem_ball_self zero_lt_one)⟩
    have hp := (mixedVolume_pos_iff_essentialCollection _).mpr
      ((essentialCollection_cons_full_iff (le_refl _) _ full C).mpr hc)
    have eq := area.2 (ballBody (m+1))
    rw [hzero, integral_zero_measure] at eq
    exact (mul_pos (by positivity : 0 < ((m+1 : ℕ) : ℝ)) hp).ne' eq.symm

theorem extremeDirections_empty_of_not_essential {m n : ℕ} (C : Fin m → Body n)
    (h : ¬ EssentialCollection C) : extremeDirections C = ∅ := by
  classical
  unfold EssentialCollection at h
  push Not at h
  obtain ⟨I,hi⟩ := h
  apply extremeDirections_empty_of_dimension C I
  · exact Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt hi)
  · have eq : collectionRank C I =
        Module.finrank ℝ (affineSpan ℝ ((∑ i ∈ I, C i : Body n) : Set (Space n))).direction :=
      congrArg (fun S : Submodule ℝ (Space n) => Module.finrank ℝ S)
        ((collectionSpan_eq_sum_direction C I).trans (direction_affineSpan ℝ _).symm)
    exact eq ▸ hi

/-- Schneider's support identity for arbitrary compact convex references with a
deficient subfamily, in every dimension. Both sides are empty. -/
theorem schneiderFor_of_not_essential {m : ℕ} (C : Fin m → Body (m+1))
    (h : ¬ EssentialCollection C) : SchneiderFor C := by
  exact ⟨0, mixedAreaMeasure_zero_of_not_essential C h, by
    rw [extremeDirections_empty_of_not_essential C h, closure_empty, Measure.support_zero]⟩

end AFEquality
