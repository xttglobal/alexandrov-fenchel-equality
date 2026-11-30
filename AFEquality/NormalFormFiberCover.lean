/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledQuadricProjective
import Mathlib.Topology.Separation.DisjointCover
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! A neighborhood of a totally disconnected compact fibre lifts to
finitely many disjoint small pieces. This is the compact-fibre step of
the dimension argument in the segment lemma. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Set Metric TopologicalSpace
open scoped Topology Function

/-- On the inverse image of an open neighborhood of y, the finite closed
pieces cover uniquely and each has diameter at most twice the chosen radius. -/
theorem small_pieces_near_fiber {X : Type*} [MetricSpace X] {K : Set X} (ck : IsCompact K)
    (f : X → Space 3) (cf : ContinuousOn f K) (y : Space 3)
    (light : TotallyDisconnectedSpace (K ∩ f ⁻¹' {y} : Set X)) {r : ℝ} (pos : 0<r) :
    ∃ (O : Set (Space 3)) (n : ℕ) (c : Fin n → X) (D : Fin n → Set X), IsOpen O ∧ y ∈ O ∧
      (∀ i, IsClosed (D i) ∧ D i ⊆ closedBall (c i) r) ∧
      ∀ x ∈ K, f x ∈ O → ∃! i, x ∈ D i := by
  classical
  let S := K ∩ f ⁻¹' {y}
  have cs : IsClosed S := cf.preimage_isClosed_of_isClosed ck.isClosed (isClosed_singleton)
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (ck.of_isClosed_subset cs inter_subset_left)
  letI : TotallyDisconnectedSpace S := light
  let U (x : S) : Opens S := ⟨ball x r,isOpen_ball⟩
  have cover : IsOpenCover U := IsOpenCover.of_sets (fun _ => isOpen_ball) (eq_univ_iff_forall.mpr
    (fun x => mem_iUnion.mpr ⟨x,mem_ball_self pos⟩))
  obtain ⟨n,W,good,all,dis⟩ := cover.exists_finite_nonempty_disjoint_clopen_cover
  choose c centers using fun i => (good i).2
  let P (i : Fin n) := ((↑) : S → X) '' (W i : Set S)
  have closed (i) : IsClosed (P i) := ((W i).isClosed.isCompact.image continuous_subtype_val).isClosed
  have ne (i) : (P i).Nonempty := Set.Nonempty.image _ (Set.nonempty_iff_ne_empty.mpr
    (fun eq => (good i).1 (SetLike.coe_injective eq)))
  let V (i : Fin n) := ball (c i).val r ∩ ⋂ j : {j // i ≠ j}, {x | infDist x (P i) < infDist x (P j.val)}
  let D (i : Fin n) := closedBall (c i).val r ∩ ⋂ j : Fin n, {x | infDist x (P i) ≤ infDist x (P j)}
  have op (i) : IsOpen (V i) := isOpen_ball.inter (isOpen_iInter_of_finite (fun j =>
    isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)))
  have cl (i) : IsClosed (D i) := isClosed_closedBall.inter (isClosed_iInter (fun j =>
    isClosed_le (continuous_infDist_pt _) (continuous_infDist_pt _)))
  have small (i) : V i ⊆ D i := by
    rintro x ⟨hx,lt⟩
    refine ⟨ball_subset_closedBall hx,mem_iInter.mpr (fun j => ?_)⟩
    by_cases eq : i=j
    · subst j
      exact (le_refl (infDist x (P i)))
    · exact (show infDist x (P i) < infDist x (P j) from mem_iInter.mp lt ⟨j,eq⟩).le
  have portion (i) : P i ⊆ V i := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨centers i hx,mem_iInter.mpr (fun j => ?_)⟩
    change infDist x.val (P i) < infDist x.val (P j.val)
    rw [infDist_zero_of_mem (mem_image_of_mem _ hx)]
    apply ((closed j.val).notMem_iff_infDist_pos (ne _)).mp
    rintro ⟨z,hz,eq⟩
    have h := (dis j.property).le_bot (show x ∈ W i ⊓ W j.val from ⟨hx,Subtype.val_injective eq ▸ hz⟩)
    exact h
  have fiber : S ⊆ ⋃ i, V i := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (all (mem_univ (⟨x,hx⟩ : S)))
    exact mem_iUnion.mpr ⟨i,portion i ⟨⟨x,hx⟩,hi,rfl⟩⟩
  let bad := K ∩ (⋃ i, V i)ᶜ
  have cb : IsCompact bad := ck.inter_right (isOpen_iUnion op).isClosed_compl
  let O := (f '' bad)ᶜ
  have oy : y ∈ O := by
    rintro ⟨x,⟨hx,hbad⟩,eq⟩
    exact hbad (fiber ⟨hx,eq⟩)
  refine ⟨O,n,fun i => (c i).val,D,(cb.image_of_continuousOn (cf.mono inter_subset_left)).isClosed.isOpen_compl,
    oy,fun i => ⟨cl i,inter_subset_left⟩,?_⟩
  intro x hx ok
  have ins : x ∈ ⋃ i, V i := by
    by_contra no
    exact ok ⟨x,⟨hx,no⟩,rfl⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp ins
  refine ⟨i,small i hi,?_⟩
  intro j hj
  by_contra diff
  have strict : infDist x (P i) < infDist x (P j) := mem_iInter.mp hi.2 ⟨j,Ne.symm diff⟩
  exact strict.not_ge (mem_iInter.mp hj.2 i)

end AFEquality.RuledQuadric
