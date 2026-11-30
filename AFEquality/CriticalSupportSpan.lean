/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.DeficientSupport
import AFEquality.SegmentVolumes

/-! The directions in the support of the ball mixed area measure span the ambient space for a critical family. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory
open scoped RealInnerProductSpace

variable {k n : ℕ}

/-- A non-point free body preserves essentiality when inserted into a critical family. -/
theorem essential_cons_of_critical (C : Fin k → Body n) (hc : CriticalCollection C) (K : Body n)
    (hd : 1 ≤ Module.finrank ℝ (affineSpan ℝ (K : Set (Space n))).direction) :
    EssentialCollection (Fin.cons K C) := by
  classical
  intro I
  let e := Fin.succEmb k
  have hsub : I.erase 0 ⊆ Finset.univ.map e := by
    intro j hj
    obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Finset.ne_of_mem_erase hj)
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  obtain ⟨J,_,hJ⟩ := Finset.subset_map_iff.mp hsub
  have rank : collectionRank C J ≤ collectionRank (Fin.cons K C) I := by
    have h : collectionSpan (Fin.cons K C) (J.map e) = collectionSpan C J := by
      unfold collectionSpan
      rw [Finset.sup_map]
      rfl
    apply Submodule.finrank_mono
    rw [← h]
    apply collectionSpan_mono
    rw [← hJ]
    exact Finset.erase_subset ..
  by_cases hne : J.Nonempty
  · have hcard := congrArg Finset.card hJ
    rw [Finset.card_map] at hcard
    by_cases h0 : 0 ∈ I
    · have he := Finset.card_erase_add_one h0
      exact (show I.card = J.card+1 by omega) ▸ (hc J hne).trans rank
    · rw [Finset.erase_eq_of_notMem h0] at hcard
      exact hcard ▸ (Nat.le_succ _).trans ((hc J hne).trans rank)
  · obtain rfl : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have he : I.erase 0 = ∅ := by simpa using hJ
    by_cases h0 : 0 ∈ I
    · have heq : I = {0} := by simpa [he] using (Finset.insert_erase h0).symm
      rw [heq,Finset.card_singleton,collectionRank_singleton,Fin.cons_zero]
      exact hd
    · rw [Finset.erase_eq_of_notMem h0] at he
      simp [he]

/-- Testing a non-point body against the unit ball and critical references gives positive mixed volume. -/
theorem afVolume_nonpoint_ball_pos (C : Fin k → Body (k+2)) (hc : CriticalCollection C)
    (K : Body (k+2)) (hd : 1 ≤ Module.finrank ℝ (affineSpan ℝ (K : Set (Space (k+2)))).direction) :
    0 < afVolume K (ballBody _) C := by
  rw [afVolume_comm]
  apply (mixedVolume_pos_iff_essentialCollection _).mpr
  apply (essentialCollection_cons_full_iff (le_refl _) _ _ _).mpr (essential_cons_of_critical C hc K hd)
  exact ⟨0,(Metric.isOpen_ball.subset_interior_iff.mpr Metric.ball_subset_closedBall)
    (Metric.mem_ball_self zero_lt_one)⟩

/-- A mixed measure whose pairing with every non-point body is positive has spanning support. -/
theorem support_spans_of_nonpoint_pairings {m : ℕ} (C : Fin m → Body (m+1))
    (full : ∀ K : Body (m+1), 1 ≤ Module.finrank ℝ (affineSpan ℝ (K : Set (Space (m+1)))).direction →
      0 < mixedVolume (Fin.cons K C)) :
    Submodule.span ℝ (((↑) : Sphere (m+1) → Space (m+1)) ''
      (mixedAreaMeasure C : Measure (Sphere (m+1))).support) = ⊤ := by
  let μ := (mixedAreaMeasure C : Measure (Sphere (m+1)))
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  by_contra hn
  let K := segmentBody 0 v
  have h0 : (0 : Space (m+1)) ∈ K := left_mem_segment ..
  have hvK : v ∈ K := right_mem_segment ..
  have hdir : v ∈ (affineSpan ℝ (K : Set (Space (m+1)))).direction := by
    rw [direction_affineSpan]
    simpa only [vsub_eq_sub,sub_zero] using vsub_mem_vectorSpan ℝ (s := (K : Set (Space (m+1)))) hvK h0
  have hdim : 0 < Module.finrank ℝ (affineSpan ℝ (K : Set (Space (m+1)))).direction :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v,hdir⟩,fun h => hn (congrArg Subtype.val h)⟩
  have strict := full K hdim
  have zero {u : Sphere (m+1)} (hu : u ∈ μ.support) : sphereSupport K u = 0 := by
    have hperp : ⟪u.val,v⟫ = 0 := Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (mem_image_of_mem _ hu)) hv
    apply le_antisymm
    · apply (support_le K (innerSL ℝ u.val)).mpr
      rintro _ ⟨s,t,_,_,_,rfl⟩
      simp [innerSL_apply_apply,hperp]
    · change 0 ≤ support K (innerSL ℝ u.val)
      simpa using le_support K (innerSL ℝ u.val) h0
  have int : (∫ u, sphereSupport K u ∂μ) = 0 := by
    calc (∫ u, sphereSupport K u ∂μ) = ∫ _, (0:ℝ) ∂μ := integral_congr_ae (Filter.mem_of_superset Measure.support_mem_ae (fun _ hu => zero hu))
         _ = 0 := by simp
  have area := (mixedAreaMeasure_represents C).2 K
  change (∫ u, sphereSupport K u ∂μ) = ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons K C) at area
  exact (mul_pos (by positivity : 0 < ((m+1 : ℕ) : ℝ)) strict).ne' (area.symm.trans int)

/-- The support of the canonical mixed area measure with the unit ball spans the ambient space. -/
theorem critical_ball_support_spans (C : Fin k → Body (k+2)) (hc : CriticalCollection C) :
    Submodule.span ℝ (((↑) : Sphere (k+2) → Space (k+2)) ''
      (mixedAreaMeasure (Fin.cons (ballBody _) C) : Measure (Sphere (k+2))).support) = ⊤ :=
  support_spans_of_nonpoint_pairings _ (afVolume_nonpoint_ball_pos C hc)

/-- The area measure of a critical codimension-one reference tuple spans the ambient space. -/
theorem critical_area_support_spans (C : Fin k → Body (k+1)) (hc : CriticalCollection C) :
    Submodule.span ℝ (((↑) : Sphere (k+1) → Space (k+1)) ''
      (mixedAreaMeasure C : Measure (Sphere (k+1))).support) = ⊤ :=
  support_spans_of_nonpoint_pairings C (fun K hd => (mixedVolume_pos_iff_essentialCollection _).mpr
    (essential_cons_of_critical C hc K hd))

end AFEquality
