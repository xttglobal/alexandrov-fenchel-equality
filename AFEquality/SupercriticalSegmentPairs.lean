/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SupercriticalProjection
import AFEquality.DirectionalSegmentProjection
import AFEquality.EssentialSegments
import AFEquality.EssentialCriterion

/-! Positivity of the three transverse segment tests used to glue translations. -/

noncomputable section
namespace AFEquality
open Set
open scoped Pointwise RealInnerProductSpace
variable {n m k : ℕ}

private theorem indices_cons (I : Finset (Fin (k+1))) :
    ∃ J : Finset (Fin k), I = J.map (Fin.succEmb k) ∨ I = insert 0 (J.map (Fin.succEmb k)) := by
  classical
  let J := Finset.univ.filter fun j : Fin k => j.succ ∈ I
  refine ⟨J,?_⟩
  by_cases hz : 0 ∈ I
  · right
    ext j
    cases j using Fin.cases <;> simp [J,hz]
  · left
    ext j
    cases j using Fin.cases <;> simp [J,hz]

private theorem span_head (K : Body n) (D : Fin k → Body n) (I : Finset (Fin k)) :
    collectionSpan (Fin.cons K D) (insert 0 (I.map (Fin.succEmb k))) =
      (affineSpan ℝ (K : Set (Space n))).direction ⊔ collectionSpan D I := by
  rw [collectionSpan,Finset.sup_insert,← collectionSpan,collectionSpan_cons_tail]
  rfl

/-- The two extra dimensions in supercriticality accommodate any two
independent segment directions. -/
theorem SupercriticalCollection.essential_two_segments (D : Fin m → Body n)
    (sc : SupercriticalCollection D) (x y : Space n) (hx : x ≠ 0) (hy : y ∉ ℝ ∙ x) :
    EssentialCollection (Fin.cons (segmentBody 0 x) (Fin.cons (segmentBody 0 y) D)) := by
  classical
  let X := segmentBody 0 x
  let Y := segmentBody 0 y
  let A := (affineSpan ℝ (X : Set (Space n))).direction
  let B := (affineSpan ℝ (Y : Set (Space n))).direction
  have endpoint (a : Space n) : a ∈ (affineSpan ℝ (segmentBody 0 a : Set (Space n))).direction := by
    rw [direction_affineSpan]
    simpa using vsub_mem_vectorSpan ℝ (s := (segmentBody 0 a : Set (Space n)))
      (right_mem_segment ℝ (0 : Space n) a) (left_mem_segment ℝ (0 : Space n) a)
  have inX : x ∈ A := endpoint x
  have inY : y ∈ B := endpoint y
  have xle : ℝ ∙ x ≤ A := (Submodule.span_singleton_le_iff_mem ..).mpr inX
  have yle : ℝ ∙ y ≤ B := (Submodule.span_singleton_le_iff_mem ..).mpr inY
  have hy0 : y ≠ 0 := fun h => hy (h ▸ Submodule.zero_mem _)
  have rx : 1 ≤ Module.finrank ℝ A := (finrank_span_singleton hx).symm.le.trans (Submodule.finrank_mono xle)
  have ry : 1 ≤ Module.finrank ℝ B := (finrank_span_singleton hy0).symm.le.trans (Submodule.finrank_mono yle)
  have both : 2 ≤ Module.finrank ℝ (A ⊔ B : Submodule ℝ (Space n)) := by
    have strict : ℝ ∙ x < A ⊔ B := lt_of_le_of_ne (xle.trans le_sup_left)
      (fun e => hy (e ▸ (show y ∈ A ⊔ B from (le_sup_right : B ≤ A ⊔ B) inY)))
    have rank := Submodule.finrank_lt_finrank_of_lt strict
    rw [finrank_span_singleton hx] at rank
    omega
  intro I
  obtain ⟨J,one⟩ := indices_cons I
  obtain ⟨L,two⟩ := indices_cons J
  have base : L.card ≤ Module.finrank ℝ (collectionSpan D L) := by
    rcases L.eq_empty_or_nonempty with rfl | h
    · simp
    · exact (Nat.le_add_right _ 2).trans (sc L h)
  have empty : collectionSpan D ∅ = ⊥ := Finset.sup_empty
  have oneX : L.card+1 ≤ Module.finrank ℝ (A ⊔ collectionSpan D L : Submodule ℝ (Space n)) := by
    rcases L.eq_empty_or_nonempty with rfl | h
    · rw [empty,sup_bot_eq]
      exact rx
    · exact (Nat.le_succ _).trans ((sc L h).trans (Submodule.finrank_mono le_sup_right))
  have oneY : L.card+1 ≤ Module.finrank ℝ (B ⊔ collectionSpan D L : Submodule ℝ (Space n)) := by
    rcases L.eq_empty_or_nonempty with rfl | h
    · rw [empty,sup_bot_eq]
      exact ry
    · exact (Nat.le_succ _).trans ((sc L h).trans (Submodule.finrank_mono le_sup_right))
  have bothXY : L.card+2 ≤ Module.finrank ℝ (A ⊔ (B ⊔ collectionSpan D L) : Submodule ℝ (Space n)) := by
    rcases L.eq_empty_or_nonempty with rfl | h
    · rw [empty,sup_bot_eq]
      exact both
    · exact (sc L h).trans (Submodule.finrank_mono (le_sup_right.trans le_sup_right))
  have card {a : ℕ} (s : Finset (Fin a)) :
      (insert 0 (s.map (Fin.succEmb a))).card = (s.map (Fin.succEmb a)).card+1 :=
    Finset.card_insert_of_notMem (by simp)
  obtain rfl | rfl := one <;> obtain rfl | rfl := two <;> unfold collectionRank
  · rw [collectionSpan_cons_tail,collectionSpan_cons_tail,Finset.card_map,Finset.card_map]
    exact base
  · rw [collectionSpan_cons_tail,span_head,Finset.card_map,card,Finset.card_map]
    exact oneY
  · rw [span_head,collectionSpan_cons_tail,card,Finset.card_map,Finset.card_map]
    exact oneX
  · rw [span_head,span_head,card,Finset.card_map,card,Finset.card_map]
    exact bothXY

theorem linearImage_segment (L : Space n →ₗ[ℝ] Space k) (x y : Space n) :
    linearImage L (segmentBody x y) = segmentBody (L x) (L y) :=
  SetLike.coe_injective (image_segment ℝ L.toAffineMap x y)

/-- Transversality of three segments and supercriticality on projecting away
the first line force a positive mixed volume. -/
theorem three_segment_positive (D : Fin m → Body (m+3)) (v : Sphere (m+3))
    (sc : SupercriticalCollection (fun j => linearImage (tangentCoordinates v) (D j)))
    (u d : Space (m+3)) (ind : u ∉ ℝ ∙ v.val) (out : d ∉ (ℝ ∙ v.val) ⊔ (ℝ ∙ u)) :
    0 < afVolume (segmentBody 0 v.val) (segmentBody 0 u) (Fin.cons (segmentBody 0 d) D) := by
  let L := tangentCoordinates v
  have nu : L u ≠ 0 := fun eq => ind ((tangentCoordinates_ker v) ▸ (LinearMap.mem_ker.mpr eq))
  have nd : L d ∉ ℝ ∙ L u := by
    rintro mem
    obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp mem
    have ker : d-a • u ∈ L.ker := LinearMap.mem_ker.mpr (by rw [map_sub,map_smul,eq,sub_self])
    have inV : d-a • u ∈ ℝ ∙ v.val := tangentCoordinates_ker v ▸ ker
    apply out
    exact Submodule.mem_sup.mpr ⟨_,inV,_,Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u),sub_add_cancel ..⟩
  have pos := (mixedVolume_pos_iff_essentialCollection _).mpr
    (sc.essential_two_segments _ (L u) (L d) nu nd)
  have proj := mixedVolume_unitSegment v (Fin.cons (segmentBody 0 u) (Fin.cons (segmentBody 0 d) D))
  have fam : (fun j => linearImage L ((Fin.cons (segmentBody 0 u) (Fin.cons (segmentBody 0 d) D) :
      Fin (m+2) → Body (m+3)) j)) = Fin.cons (segmentBody 0 (L u)) (Fin.cons (segmentBody 0 (L d))
        (fun j => linearImage L (D j))) := by
    funext j
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun _ => rfl) k) j <;> simp [linearImage_segment]
  rw [show tangentCoordinates v = L from rfl,fam] at proj
  exact pos_of_mul_pos_right (proj ▸ pos) (by positivity)

end AFEquality
