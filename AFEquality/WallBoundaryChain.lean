/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ParabolicWidth
import Mathlib.Topology.Connected.Clopen

/-! Finite chains on the boundary of a planar wall.
A local estimate propagates from one side of a connected boundary arc
to all its sides in at most the number of distinct supporting lines. -/

namespace AFEquality.Parabolic
open Set

theorem propagate_on_finite_closed_cover {X : Type*} [TopologicalSpace X] [T1Space X]
    {ι : Type*} [Fintype ι] {A : Set X} (connected : IsPreconnected A)
    (F : ι → Set X) (closed : ∀ i, IsClosed (F i)) (cover : ∀ x ∈ A, ∃ i, x ∈ F i)
    (P : ℕ → X → Prop) (mono : ∀ k x, P k x → P (k+1) x)
    (step : ∀ k i x y, x ∈ A → y ∈ A → x ∈ F i → y ∈ F i → P k x → P (k+1) y)
    {p : X} (base : p ∈ A) (start : P 0 p) : ∀ y ∈ A, P (Fintype.card ι) y := by
  classical
  let U (I : Finset ι) : Set X := ⋃ i ∈ I, F i
  have compactCover (I : Finset ι) : IsClosed (U I) := I.finite_toSet.isClosed_biUnion (fun i _ => closed i)
  have inU {x : X} {I : Finset ι} : x ∈ U I ↔ ∃ i ∈ I, x ∈ F i := by simp [U]
  have seed (k) : P k p := by induction k with | zero => exact start | succ k ih => exact mono k p ih
  have growth (k : ℕ) : (∀ y ∈ A, P k y) ∨
      ∃ I : Finset ι, I.card=k ∧ ∀ y ∈ A, y ∈ U I → P k y := by
    induction k with
    | zero =>
      refine Or.inr ⟨∅,rfl,?_⟩
      intro y _ h
      simp [U] at h
    | succ k ih =>
      rcases ih with done | ⟨I,card,good⟩
      · exact Or.inl fun y hy => mono k y (done y hy)
      by_cases done : A ⊆ U I
      · exact Or.inl fun y hy => mono k y (good y hy (done hy))
      obtain ⟨z,az,zout⟩ := not_subset.mp done
      have covers : A ⊆ ({p} ∪ U I) ∪ U Iᶜ := by
        intro x hx
        obtain ⟨j,hj⟩ := cover x hx
        by_cases mem : j ∈ I
        · exact Or.inl (Or.inr (inU.mpr ⟨j,mem,hj⟩))
        · exact Or.inr (inU.mpr ⟨j,Finset.mem_compl.mpr mem,hj⟩)
      have other : z ∈ U Iᶜ := by
        obtain ⟨j,hj⟩ := cover z az
        exact inU.mpr ⟨j,Finset.mem_compl.mpr (fun mem => zout (inU.mpr ⟨j,mem,hj⟩)),hj⟩
      obtain ⟨x,ax,first,both⟩ := isPreconnected_closed_iff.mp connected _ _
        (isClosed_singleton.union (compactCover I)) (compactCover _) covers
        ⟨p,base,Or.inl (mem_singleton _)⟩ ⟨z,az,other⟩
      obtain ⟨j,new,xj⟩ := inU.mp both
      have current : P k x := first.elim (fun e => (mem_singleton_iff.mp e) ▸ seed k) (good x ax)
      refine Or.inr ⟨insert j I,by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp new),card],?_⟩
      intro y ay hy
      obtain ⟨l,hl,yl⟩ := inU.mp hy
      rcases Finset.mem_insert.mp hl with rfl | old
      · exact step k l x y ax ay xj yl current
      · exact mono k y (good y ay (inU.mpr ⟨l,old,yl⟩))
  rcases growth (Fintype.card ι) with done | ⟨I,card,good⟩
  · exact done
  · intro y hy
    obtain ⟨j,hj⟩ := cover y hy
    exact good y hy (inU.mpr ⟨j,I.eq_univ_of_card card ▸ Finset.mem_univ _,hj⟩)

/-- If at most n closed sides cover the boundary near p, and each side
propagates a height bound and a short distance bound, the whole boundary
is trapped there. The closed complement of the ball is the last member
of the cover. A chain starting at p cannot reach that member. -/
theorem boundary_trapped_by_short_sides {X : Type*} [MetricSpace X]
    {A : Set X} (connected : IsPreconnected A) {p : X} (base : p ∈ A)
    {n : ℕ} (F : Fin n → Set X) (closed : ∀ i, IsClosed (F i)) (H : X → ℝ)
    {r d h : ℝ} (nonneg : 0 ≤ h) (stepNonneg : 0 ≤ d) (start : H p ≤ h)
    (room : (n+1 : ℕ)*d < r)
    (cover : ∀ x ∈ A ∩ Metric.ball p r, ∃ i, x ∈ F i)
    (move : ∀ i, ∀ x ∈ A ∩ (F i ∩ Metric.closedBall p r), ∀ y ∈ A ∩ (F i ∩ Metric.closedBall p r),
      H x ≤ 9^n*h → dist x y ≤ d ∧ H y ≤ 9*H x) :
    A ⊆ Metric.closedBall p ((n+1 : ℕ)*d) := by
  classical
  let G : Fin (n+1) → Set X := Fin.cons (Metric.ball p r)ᶜ (fun i => F i ∩ Metric.closedBall p r)
  let P (k : ℕ) (z : X) := n+1 < k ∨ (dist z p ≤ (k:ℝ)*d ∧ H z ≤ 9^k*h)
  have c (j) : IsClosed (G j) := Fin.cases Metric.isOpen_ball.isClosed_compl
    (fun i => (closed i).inter Metric.isClosed_closedBall) j
  have cov (x) (hx : x ∈ A) : ∃ j, x ∈ G j := by
    by_cases inside : x ∈ Metric.ball p r
    · obtain ⟨i,hi⟩ := cover _ ⟨hx,inside⟩
      exact ⟨i.succ,hi,Metric.ball_subset_closedBall inside⟩
    · exact ⟨0,inside⟩
  have inc (k : ℕ) (z : X) : P k z → P (k+1) z := by
    rintro (past | ⟨dst,hi⟩)
    · exact Or.inl (by omega)
    · right
      constructor
      · rw [Nat.cast_add_one]; linarith
      · apply hi.trans
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) nonneg
  have pass (k) (j : Fin (n+1)) (x y : X) (ax : x ∈ A) (ay : y ∈ A)
      (gx : x ∈ G j) (gy : y ∈ G j) (px : P k x) : P (k+1) y := by
    by_cases past : n+1 < k+1
    · exact Or.inl past
    obtain prior | ⟨distx,high⟩ := px
    · omega
    have kn : k ≤ n := by omega
    have inner : x ∈ Metric.ball p r := Metric.mem_ball.mpr (distx.trans_lt
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast kn.trans (Nat.le_succ n)) stepNonneg).trans_lt room))
    refine Fin.cases (motive := fun j => x ∈ G j → y ∈ G j → P (k+1) y) ?_ ?_ j gx gy
    · exact fun out _ => False.elim (out inner)
    · intro i xg yg
      obtain ⟨len,hY⟩ := move i x ⟨ax,xg⟩ y ⟨ay,yg⟩ (high.trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) kn) nonneg))
      refine Or.inr ⟨?_,?_⟩
      · rw [Nat.cast_add_one]
        linarith only [dist_triangle y x p,dist_comm y x,len,distx]
      · rw [pow_succ]
        linarith only [hY,mul_le_mul_of_nonneg_left high (by norm_num : (0:ℝ) ≤ 9)]
  have reach := propagate_on_finite_closed_cover connected G c cov P inc pass base (Or.inr (by simp [start]))
  rw [Fintype.card_fin] at reach
  intro y hy
  exact ((reach y hy).resolve_left (lt_irrefl _)).1

end AFEquality.Parabolic
