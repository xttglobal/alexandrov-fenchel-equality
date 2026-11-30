/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallDiscSides

/-! The intrinsic boundary of the intersection of the two planar contact
flats is covered near the box by at most four supporting lines. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module

private theorem frontier_in_span {C : Set (Space 3)} {P : AffineSubspace ℝ (Space 3)}
    (span : affineSpan ℝ C=P) (x : P) :
    (x : Space 3) ∈ intrinsicFrontier ℝ C ↔ x ∈ frontier (Subtype.val ⁻¹' C : Set P) := by
  subst P
  constructor
  · intro h
    obtain ⟨y,hy,eq⟩ := mem_intrinsicFrontier.mp h
    exact Subtype.ext eq ▸ hy
  · exact fun h => mem_intrinsicFrontier.mpr ⟨x,h,rfl⟩

private theorem shared_span_boundary {C D : Set (Space 3)} (closed : IsClosed C)
    (inc : C ⊆ D) (same : affineSpan ℝ C=affineSpan ℝ D) :
    C ∩ intrinsicFrontier ℝ D ⊆ intrinsicFrontier ℝ C := by
  intro x hx
  let z : affineSpan ℝ D := ⟨x,subset_affineSpan ℝ D (inc hx.1)⟩
  apply (frontier_in_span same z).mpr
  have h := (frontier_in_span rfl z).mp hx.2
  exact ⟨subset_closure hx.1,fun inside => h.2 (interior_mono (preimage_mono inc) inside)⟩

theorem actual_intersection_sides {P : AffineSubspace ℝ (Space 3)} [Nonempty P] {R : ℝ}
    (frame : WallDiscFrame P R) (S : Fin 2 → Set (Space 3)) (cv : ∀ j, Convex ℝ (S j))
    (comp : ∀ j, IsCompact (S j)) (span : ∀ j, affineSpan ℝ (S j)=P)
    (gen : ∀ j, S j=convexHull ℝ (S j ∩ sphere 0 R))
    (ne : (S 0 ∩ S 1).Nonempty) (shared : affineSpan ℝ (S 0 ∩ S 1)=P) :
    let C := S 0 ∩ S 1
    ∃ (m : ℕ) (lines : Fin m → Set (Space 3)) (slot : Fin m → Fin 2), m ≤ 4 ∧
      (∀ i, IsClosed (lines i)) ∧
      (∀ i, ∀ x ∈ lines i, ∀ y ∈ lines i, ∀ t : ℝ, AffineMap.lineMap x y t ∈ lines i) ∧
      (∀ i, lines i ∩ ball 0 (R/4) ⊆ S (slot i)) ∧
      (∀ i, C ∩ lines i ⊆ intrinsicFrontier ℝ C) ∧
      ∀ x ∈ intrinsicFrontier ℝ C, ‖x‖ < R/4 → ∃ i, x ∈ lines i := by
  classical
  let C := S 0 ∩ S 1
  have sub (j : Fin 2) : C ⊆ S j := by fin_cases j; exact inter_subset_left; exact inter_subset_right
  choose m L count closed line fill bd cover using
    fun j => frame.actual_sides (cv j) (comp j) (ne.mono (sub j)) (span j) (gen j)
  let I := (j : Fin 2) × Fin (m j)
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I,fun i => L (e.symm i).1 (e.symm i).2,fun i => (e.symm i).1,?_,
    fun i => closed _ _,fun i => line _ _,fun i => fill _ _,?_,?_⟩
  · change Fintype.card ((j : Fin 2) × Fin (m j)) ≤ 4
    rw [Fintype.card_sigma,Fin.sum_univ_two,Fintype.card_fin,Fintype.card_fin]
    have a := count 0; have b := count 1
    omega
  · intro i x hx
    let j := (e.symm i).1
    apply shared_span_boundary ((comp 0).isClosed.inter (comp 1).isClosed) (sub j) (shared.trans (span j).symm)
    exact ⟨hx.1,bd j _ ⟨sub j hx.1,hx.2⟩⟩
  · intro x hx size
    have xc := intrinsicFrontier_subset ((comp 0).isClosed.inter (comp 1).isClosed) hx
    let z : P := ⟨x,shared ▸ subset_affineSpan ℝ C xc⟩
    have both := (frontier_in_span shared z).mp hx
    change z ∈ frontier ((Subtype.val ⁻¹' S 0 : Set P) ∩ (Subtype.val ⁻¹' S 1 : Set P)) at both
    have branch := frontier_inter_subset _ _ both
    have lift (j : Fin 2) (fr : z ∈ frontier (Subtype.val ⁻¹' S j : Set P)) :
        ∃ i, x ∈ L (e.symm i).1 (e.symm i).2 := by
      obtain ⟨k,hk⟩ := cover j x ((frontier_in_span (span j) z).mpr fr) size
      exact ⟨e ⟨j,k⟩,by rw [e.symm_apply_apply]; exact hk⟩
    exact branch.elim (fun h => lift 0 h.1) (fun h => lift 1 h.2)

end AFEquality.Parabolic
