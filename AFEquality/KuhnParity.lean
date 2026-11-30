/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CubicalLabels

/-! Finite-cube Poincaré–Miranda dependency. The proof uses the Kuhn triangulation of the cube. -/

set_option autoImplicit false

namespace AFEquality.Cubical

open Finset

/-! ## A parity tool -/

/-- A fixed-point-free involution of a finite set pairs it up. -/
theorem even_card_of_involution {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α)
    (hmaps : ∀ a ∈ s, f a ∈ s) (hinv : ∀ a ∈ s, f (f a) = a) (hne : ∀ a ∈ s, f a ≠ a) :
    Even s.card := by
  induction s using Finset.strongInduction with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · have hfa : f a ∈ s := hmaps a ha
      have hane : a ≠ f a := (hne a ha).symm
      have hpair : ({a, f a} : Finset α) ⊆ s := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact ha
        · rw [Finset.mem_singleton] at hy'; exact hy' ▸ hfa
      have hsub : s \ {a, f a} ⊂ s := by
        refine Finset.ssubset_iff_of_subset Finset.sdiff_subset |>.mpr ⟨a, ha, ?_⟩
        simp
      have hmem : ∀ x ∈ s \ {a, f a}, x ∈ s ∧ x ≠ a ∧ x ≠ f a := by
        intro x hx
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx
        exact ⟨hx.1, fun h => hx.2 (Or.inl h), fun h => hx.2 (Or.inr h)⟩
      have hmaps' : ∀ x ∈ s \ {a, f a}, f x ∈ s \ {a, f a} := by
        intro x hx
        obtain ⟨hxs, hxa, hxfa⟩ := hmem x hx
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨hmaps x hxs, ?_⟩
        rintro (h | h)
        · exact hxfa (by rw [← h, hinv x hxs])
        · refine hxa ?_
          have := congrArg f h
          rwa [hinv x hxs, hinv a ha] at this
      have heven := ih (s \ {a, f a}) hsub hmaps'
        (fun x hx => hinv x (hmem x hx).1) (fun x hx => hne x (hmem x hx).1)
      have hc2 : ({a, f a} : Finset α).card = 2 := Finset.card_pair hane
      have hsum : (s \ {a, f a}).card + ({a, f a} : Finset α).card = s.card :=
        Finset.card_sdiff_add_card_eq_card hpair
      obtain ⟨c, hc⟩ := heven
      refine ⟨c + 1, ?_⟩
      omega

/-- Splitting a finite set by an involution: only its fixed points matter mod 2. -/
theorem card_modEq_card_fixed {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α)
    (hmaps : ∀ a ∈ s, f a ∈ s) (hinv : ∀ a ∈ s, f (f a) = a) :
    s.card % 2 = (s.filter fun a => f a = a).card % 2 := by
  classical
  have hsplit : (s.filter fun a => f a = a).card + (s.filter fun a => ¬ f a = a).card = s.card :=
    Finset.card_filter_add_card_filter_not (s := s) (p := fun a => f a = a)
  have hMeven : Even (s.filter fun a => ¬ f a = a).card := by
    refine even_card_of_involution _ f (fun a ha => ?_) (fun a ha => ?_) (fun a ha => ?_)
    · rw [Finset.mem_filter] at ha ⊢
      refine ⟨hmaps a ha.1, ?_⟩
      rw [hinv a ha.1]
      exact fun hcon => ha.2 hcon.symm
    · exact hinv a (Finset.mem_filter.mp ha).1
    · exact (Finset.mem_filter.mp ha).2
  obtain ⟨c, hc⟩ := hMeven
  omega

/-! ## Kuhn simplices and the pivot

Dimension is written `n + 1` throughout, so that `0` and `Fin.last n` are
available as directions and `Fin (n + 2)` indexes the vertices.
-/

/-- The cyclic shift of the `n + 1` directions, written on values so that every
step is `omega`-visible. -/
def rot (n : ℕ) : Equiv.Perm (Fin (n + 1)) where
  toFun t := ⟨((t : ℕ) + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  invFun t := ⟨((t : ℕ) + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  left_inv t := by
    refine Fin.ext ?_
    have ht : (t : ℕ) < n + 1 := t.isLt
    show (((t : ℕ) + 1) % (n + 1) + n) % (n + 1) = (t : ℕ)
    rcases Nat.lt_or_ge ((t : ℕ) + 1) (n + 1) with h | h
    · rw [Nat.mod_eq_of_lt h]
      have he : (t : ℕ) + 1 + n = (t : ℕ) + (n + 1) := by ring
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
    · have h1 : (t : ℕ) + 1 = n + 1 := by omega
      rw [h1, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n < n + 1)]
      omega
  right_inv t := by
    refine Fin.ext ?_
    have ht : (t : ℕ) < n + 1 := t.isLt
    show (((t : ℕ) + n) % (n + 1) + 1) % (n + 1) = (t : ℕ)
    rcases Nat.eq_zero_or_pos (t : ℕ) with h | h
    · rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n < n + 1), Nat.mod_self]
    · have h1 : (t : ℕ) + n = (n + 1) + ((t : ℕ) - 1) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : (t : ℕ) - 1 < n + 1)]
      have h2 : (t : ℕ) - 1 + 1 = (t : ℕ) := by omega
      rw [h2, Nat.mod_eq_of_lt ht]

theorem rot_val {n : ℕ} (t : Fin (n + 1)) : ((rot n t : Fin (n + 1)) : ℕ) = ((t : ℕ) + 1) % (n + 1) :=
  rfl

theorem rot_symm_val {n : ℕ} (t : Fin (n + 1)) :
    (((rot n).symm t : Fin (n + 1)) : ℕ) = ((t : ℕ) + n) % (n + 1) := rfl

theorem rot_symm_val_of_pos {n : ℕ} {t : Fin (n + 1)} (h : 0 < (t : ℕ)) :
    (((rot n).symm t : Fin (n + 1)) : ℕ) = (t : ℕ) - 1 := by
  have ht := t.isLt
  rw [rot_symm_val]
  have : (t : ℕ) + n = (n + 1) + ((t : ℕ) - 1) := by omega
  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem rot_symm_val_zero {n : ℕ} {t : Fin (n + 1)} (h : (t : ℕ) = 0) :
    (((rot n).symm t : Fin (n + 1)) : ℕ) = n := by
  rw [rot_symm_val, h, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n < n + 1)]

/-! ## Simplices, vertices and the pivot -/

/-- A simplex of the Kuhn triangulation of `{0,…,N}^d`: a base corner of a unit
sub-cube and an order of the `d` directions. -/
abbrev KS (d N : ℕ) := (Fin d → Fin N) × Equiv.Perm (Fin d)

/-- The `j`-th vertex of a Kuhn simplex, as a grid point. -/
def kvert {d N : ℕ} (s : KS d N) (j : ℕ) : Fin d → ℕ :=
  fun i => (s.1 i : ℕ) + if ((s.2.symm i : Fin d) : ℕ) < j then 1 else 0

theorem kvert_apply {d N : ℕ} (s : KS d N) (j : ℕ) (i : Fin d) :
    kvert s j i = (s.1 i : ℕ) + if ((s.2.symm i : Fin d) : ℕ) < j then 1 else 0 := rfl

theorem kvert_le {d N : ℕ} (s : KS d N) (j : ℕ) (i : Fin d) : kvert s j i ≤ N := by
  have := (s.1 i).isLt
  rw [kvert_apply]
  split <;> omega

/-- Raise one coordinate of the base. -/
def bumpUp {d N : ℕ} (b : Fin d → Fin N) (e : Fin d)
    (h : (b e : ℕ) + 1 < N) : Fin d → Fin N :=
  fun i => if hi : i = e then ⟨(b i : ℕ) + 1, by rw [hi]; exact h⟩ else b i

/-- Lower one coordinate of the base. -/
def bumpDown {d N : ℕ} (b : Fin d → Fin N) (e : Fin d) : Fin d → Fin N :=
  fun i => if i = e then ⟨(b i : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) (b i).isLt⟩ else b i

theorem bumpUp_val {d N : ℕ} (b : Fin d → Fin N) (e : Fin d)
    (h : (b e : ℕ) + 1 < N) (i : Fin d) :
    ((bumpUp b e h i : Fin N) : ℕ) = (b i : ℕ) + if i = e then 1 else 0 := by
  unfold bumpUp
  split <;> simp_all

theorem bumpDown_val {d N : ℕ} (b : Fin d → Fin N) (e : Fin d) (i : Fin d) :
    ((bumpDown b e i : Fin N) : ℕ) = (b i : ℕ) - if i = e then 1 else 0 := by
  unfold bumpDown
  split <;> simp_all

theorem bumpDown_bumpUp {d N : ℕ} (b : Fin d → Fin N) (e : Fin d) (h : (b e : ℕ) + 1 < N) :
    bumpDown (bumpUp b e h) e = b := by
  funext i
  refine Fin.ext ?_
  rw [bumpDown_val, bumpUp_val]
  split <;> omega

theorem bumpUp_bumpDown {d N : ℕ} (b : Fin d → Fin N) (e : Fin d) (h : 0 < (b e : ℕ))
    (h' : ((bumpDown b e e : Fin N) : ℕ) + 1 < N) :
    bumpUp (bumpDown b e) e h' = b := by
  funext i
  refine Fin.ext ?_
  rw [bumpUp_val, bumpDown_val]
  split_ifs with hi
  · have hbi : (0:ℕ) < (b i : ℕ) := by rw [hi]; exact h
    omega
  · omega

/-! ## Facet sharing

The three pivots. Each keeps every vertex of the facet, so the labels of the
facet are unchanged; only the deleted vertex moves.
-/

/-- Middle pivot: swapping two adjacent directions in the order moves only the
`j`-th vertex, so every other vertex — the whole facet — is unchanged. -/
theorem kvert_swap {n N : ℕ} (s : KS (n + 1) N) {jv : ℕ} (hj1 : 1 ≤ jv) (hj2 : jv ≤ n)
    {m : ℕ} (hm : m ≠ jv) :
    kvert ((s.1,
        (Equiv.swap (⟨jv - 1, by omega⟩ : Fin (n + 1)) (⟨jv, by omega⟩ : Fin (n + 1))).trans s.2))
      m = kvert s m := by
  funext i
  set pa : Fin (n + 1) := ⟨jv - 1, by omega⟩ with hpa
  set pb : Fin (n + 1) := ⟨jv, by omega⟩ with hpb
  set p : Fin (n + 1) := s.2.symm i with hp
  have hsymm : ((Equiv.swap pa pb).trans s.2).symm i = Equiv.swap pa pb p := by
    simp [hp]
  have hpav : (pa : ℕ) = jv - 1 := rfl
  have hpbv : (pb : ℕ) = jv := rfl
  simp only [kvert_apply, hsymm, ← hp]
  by_cases h1 : p = pa
  · rw [h1, Equiv.swap_apply_left, hpav, hpbv]
    congr 1
    by_cases hlt : jv < m
    · rw [if_pos hlt, if_pos (by omega)]
    · rw [if_neg hlt, if_neg (by omega)]
  · by_cases h2 : p = pb
    · rw [h2, Equiv.swap_apply_right, hpav, hpbv]
      congr 1
      by_cases hlt : jv < m
      · rw [if_pos (by omega), if_pos hlt]
      · rw [if_neg (by omega), if_neg hlt]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Zero pivot: stepping the base along the first direction of the order and
rotating the order renumbers the facet's vertices by one. -/
theorem kvert_rot {n N : ℕ} (s : KS (n + 1) N) (h : (s.1 (s.2 0) : ℕ) + 1 < N)
    {m : ℕ} (hm : m ≤ n) :
    kvert ((bumpUp s.1 (s.2 0) h, (rot n).trans s.2) : KS (n + 1) N) m = kvert s (m + 1) := by
  funext i
  set p : Fin (n + 1) := s.2.symm i with hp
  have hsymm : ((rot n).trans s.2).symm i = (rot n).symm p := by
    simp [hp]
  have hiff : (i = s.2 0) ↔ ((p : ℕ) = 0) := by
    constructor
    · intro hi
      rw [hp, hi]
      simp
    · intro hv
      have hp0 : p = 0 := Fin.ext (by simpa using hv)
      rw [hp] at hp0
      have := congrArg s.2 hp0
      simpa using this
  simp only [kvert_apply, hsymm, bumpUp_val, ← hp]
  rcases Nat.eq_zero_or_pos ((p : ℕ)) with hz | hz
  · rw [if_pos (hiff.mpr hz), rot_symm_val_zero hz, if_neg (by omega), if_pos (by omega)]
  · have hne : ¬ (i = s.2 0) := fun hc => by
      have := hiff.mp hc
      omega
    rw [if_neg hne, rot_symm_val_of_pos hz]
    congr 1
    by_cases hlt : (p : ℕ) < m + 1
    · rw [if_pos (by omega), if_pos hlt]
    · rw [if_neg (by omega), if_neg hlt]

/-- Last pivot: stepping the base back along the last direction of the order and
rotating the order the other way renumbers the facet's vertices by one. -/
theorem kvert_rot_symm {n N : ℕ} (s : KS (n + 1) N) (h : 0 < (s.1 (s.2 (Fin.last n)) : ℕ))
    {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ n + 1) :
    kvert ((bumpDown s.1 (s.2 (Fin.last n)), (rot n).symm.trans s.2) : KS (n + 1) N) m
      = kvert s (m - 1) := by
  funext i
  set p : Fin (n + 1) := s.2.symm i with hp
  have hsymm : ((rot n).symm.trans s.2).symm i = rot n p := by
    simp [hp]
  have hiff : (i = s.2 (Fin.last n)) ↔ ((p : ℕ) = n) := by
    constructor
    · intro hi
      rw [hp, hi]
      simp
    · intro hv
      have hpl : p = Fin.last n := Fin.ext (by simpa using hv)
      rw [hp] at hpl
      have := congrArg s.2 hpl
      simpa using this
  have hplt : (p : ℕ) < n + 1 := p.isLt
  simp only [kvert_apply, hsymm, bumpDown_val, ← hp, rot_val]
  rcases Nat.lt_or_ge ((p : ℕ)) n with hlt | hge
  · have hne : ¬ (i = s.2 (Fin.last n)) := fun hc => by
      have := hiff.mp hc
      omega
    rw [if_neg hne, Nat.mod_eq_of_lt (by omega)]
    simp only [Nat.sub_zero]
    congr 1
    by_cases hc : (p : ℕ) < m - 1
    · rw [if_pos (by omega), if_pos hc]
    · rw [if_neg (by omega), if_neg hc]
  · have hpn : (p : ℕ) = n := by omega
    have hiv : i = s.2 (Fin.last n) := hiff.mpr hpn
    have hbi : 0 < (s.1 i : ℕ) := by rw [hiv]; exact h
    rw [if_pos hiv, hpn, Nat.mod_self, if_pos (by omega), if_neg (by omega)]
    omega

/-! ## The pivot as a total involution on (simplex, deleted vertex) pairs -/

theorem rot_last (n : ℕ) : rot n (Fin.last n) = 0 := by
  refine Fin.ext ?_
  rw [rot_val]
  simp

theorem rot_symm_zero (n : ℕ) : (rot n).symm (0 : Fin (n + 1)) = Fin.last n := by
  refine Fin.ext ?_
  rw [rot_symm_val_zero (by simp)]
  simp

theorem symm_trans_trans {α : Type*} (e π : Equiv.Perm α) : e.symm.trans (e.trans π) = π := by
  refine Equiv.ext fun x => ?_
  simp

theorem trans_symm_trans {α : Type*} (e π : Equiv.Perm α) : e.trans (e.symm.trans π) = π := by
  refine Equiv.ext fun x => ?_
  simp

/-- The neighbouring simplex across the facet opposite vertex `j`, together with
the index of that same facet in it. The pair is left unchanged exactly when the
facet lies in the boundary of the cube. -/
def pivot {n N : ℕ} (p : KS (n + 1) N × Fin (n + 2)) : KS (n + 1) N × Fin (n + 2) :=
  if h0 : (p.2 : ℕ) = 0 then
    if h : (p.1.1 (p.1.2 0) : ℕ) + 1 < N then
      ((bumpUp p.1.1 (p.1.2 0) h, (rot n).trans p.1.2), Fin.last (n + 1))
    else p
  else if hl : (p.2 : ℕ) = n + 1 then
    if h : 0 < (p.1.1 (p.1.2 (Fin.last n)) : ℕ) then
      ((bumpDown p.1.1 (p.1.2 (Fin.last n)), (rot n).symm.trans p.1.2), 0)
    else p
  else
    ((p.1.1, (Equiv.swap (⟨(p.2 : ℕ) - 1, by have := p.2.isLt; omega⟩ : Fin (n + 1))
        (⟨(p.2 : ℕ), by have := p.2.isLt; omega⟩ : Fin (n + 1))).trans p.1.2), p.2)

theorem pivot_zero {n N : ℕ} (s : KS (n + 1) N) (j : Fin (n + 2)) (hj : (j : ℕ) = 0)
    (h : (s.1 (s.2 0) : ℕ) + 1 < N) :
    pivot (s, j) = ((bumpUp s.1 (s.2 0) h, (rot n).trans s.2), Fin.last (n + 1)) := by
  simp only [pivot]
  rw [dif_pos hj, dif_pos h]

theorem pivot_zero_fix {n N : ℕ} (s : KS (n + 1) N) (j : Fin (n + 2)) (hj : (j : ℕ) = 0)
    (h : ¬ ((s.1 (s.2 0) : ℕ) + 1 < N)) : pivot (s, j) = (s, j) := by
  simp only [pivot]
  rw [dif_pos hj, dif_neg h]

theorem pivot_last {n N : ℕ} (s : KS (n + 1) N) (j : Fin (n + 2)) (hj : (j : ℕ) = n + 1)
    (h : 0 < (s.1 (s.2 (Fin.last n)) : ℕ)) :
    pivot (s, j) = ((bumpDown s.1 (s.2 (Fin.last n)), (rot n).symm.trans s.2), 0) := by
  simp only [pivot]
  rw [dif_neg (by omega : ¬ ((j : ℕ) = 0)), dif_pos hj, dif_pos h]

theorem pivot_last_fix {n N : ℕ} (s : KS (n + 1) N) (j : Fin (n + 2)) (hj : (j : ℕ) = n + 1)
    (h : ¬ (0 < (s.1 (s.2 (Fin.last n)) : ℕ))) : pivot (s, j) = (s, j) := by
  simp only [pivot]
  rw [dif_neg (by omega : ¬ ((j : ℕ) = 0)), dif_pos hj, dif_neg h]

theorem pivot_mid {n N : ℕ} (s : KS (n + 1) N) (j : Fin (n + 2)) (hj1 : 1 ≤ (j : ℕ))
    (hj2 : (j : ℕ) ≤ n) :
    pivot (s, j) = ((s.1, (Equiv.swap (⟨(j : ℕ) - 1, by omega⟩ : Fin (n + 1))
        (⟨(j : ℕ), by omega⟩ : Fin (n + 1))).trans s.2), j) := by
  simp only [pivot]
  rw [dif_neg (by omega : ¬ ((j : ℕ) = 0)), dif_neg (by omega : ¬ ((j : ℕ) = n + 1))]

theorem swap_trans_swap_trans {α : Type*} [DecidableEq α] (a b : α) (π : Equiv.Perm α) :
    (Equiv.swap a b).trans ((Equiv.swap a b).trans π) = π := by
  refine Equiv.ext fun x => ?_
  show π (Equiv.swap a b (Equiv.swap a b x)) = π x
  rw [Equiv.swap_apply_self]

/-- **The pivot is an involution.** -/
theorem pivot_pivot {n N : ℕ} (p : KS (n + 1) N × Fin (n + 2)) : pivot (pivot p) = p := by
  obtain ⟨s, j⟩ := p
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
  · by_cases h : (s.1 (s.2 0) : ℕ) + 1 < N
    · rw [pivot_zero s j hj0 h]
      have hlast : ((rot n).trans s.2) (Fin.last n) = s.2 0 := by
        show s.2 (rot n (Fin.last n)) = s.2 0
        rw [rot_last]
      have hpos : 0 < ((bumpUp s.1 (s.2 0) h) (((rot n).trans s.2) (Fin.last n)) : ℕ) := by
        rw [hlast, bumpUp_val]
        simp
      rw [pivot_last (bumpUp s.1 (s.2 0) h, (rot n).trans s.2) (Fin.last (n + 1)) (by simp) hpos]
      show ((bumpDown (bumpUp s.1 (s.2 0) h) (((rot n).trans s.2) (Fin.last n)),
        (rot n).symm.trans ((rot n).trans s.2)), (0 : Fin (n + 2))) = (s, j)
      rw [hlast, bumpDown_bumpUp, symm_trans_trans]
      exact Prod.ext rfl (Fin.ext hj0.symm)
    · rw [pivot_zero_fix s j hj0 h, pivot_zero_fix s j hj0 h]
  · rcases Nat.lt_or_ge (j : ℕ) (n + 1) with hjlt | hjge
    · rw [pivot_mid s j hjpos (by omega)]
      rw [pivot_mid (s.1, _) j hjpos (by omega)]
      show ((s.1, _), j) = (s, j)
      rw [swap_trans_swap_trans]
    · have hj : (j : ℕ) = n + 1 := by have := j.isLt; omega
      by_cases h : 0 < (s.1 (s.2 (Fin.last n)) : ℕ)
      · rw [pivot_last s j hj h]
        have hzero : ((rot n).symm.trans s.2) (0 : Fin (n + 1)) = s.2 (Fin.last n) := by
          show s.2 ((rot n).symm 0) = s.2 (Fin.last n)
          rw [rot_symm_zero]
        have hlt : ((bumpDown s.1 (s.2 (Fin.last n))) (((rot n).symm.trans s.2) 0) : ℕ) + 1 < N := by
          rw [hzero, bumpDown_val, if_pos rfl]
          have := (s.1 (s.2 (Fin.last n))).isLt
          omega
        rw [pivot_zero (bumpDown s.1 (s.2 (Fin.last n)), (rot n).symm.trans s.2) 0 rfl hlt]
        show ((bumpUp (bumpDown s.1 (s.2 (Fin.last n))) (((rot n).symm.trans s.2) 0) hlt,
          (rot n).trans ((rot n).symm.trans s.2)), Fin.last (n + 1)) = (s, j)
        rw [trans_symm_trans]
        refine Prod.ext ?_ (Fin.ext (by simpa using hj.symm))
        show (bumpUp (bumpDown s.1 (s.2 (Fin.last n))) (((rot n).symm.trans s.2) 0) hlt, s.2)
          = (s.1, s.2)
        refine Prod.ext ?_ rfl
        show bumpUp (bumpDown s.1 (s.2 (Fin.last n))) (((rot n).symm.trans s.2) 0) hlt = s.1
        revert hlt
        rw [hzero]
        intro hlt'
        exact bumpUp_bumpDown s.1 (s.2 (Fin.last n)) h hlt' 
      · rw [pivot_last_fix s j hj h, pivot_last_fix s j hj h]

theorem pivot_eq_self_iff {n N : ℕ} (s : KS (n + 1) N) (j : Fin (n + 2)) :
    pivot (s, j) = (s, j) ↔
      ((j : ℕ) = 0 ∧ (s.1 (s.2 0) : ℕ) + 1 = N) ∨
        ((j : ℕ) = n + 1 ∧ (s.1 (s.2 (Fin.last n)) : ℕ) = 0) := by
  constructor
  · intro hfix
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
    · by_cases h : (s.1 (s.2 0) : ℕ) + 1 < N
      · exfalso
        rw [pivot_zero s j hj0 h] at hfix
        have hv : ((Fin.last (n + 1) : Fin (n + 2)) : ℕ) = (j : ℕ) :=
          congrArg (fun q => (q.2 : ℕ)) hfix
        rw [Fin.val_last] at hv
        omega
      · exact Or.inl ⟨hj0, by have := (s.1 (s.2 0)).isLt; omega⟩
    · rcases Nat.lt_or_ge (j : ℕ) (n + 1) with hjlt | hjge
      · exfalso
        rw [pivot_mid s j hjpos (by omega)] at hfix
        have hv2 : (Equiv.swap (⟨(j : ℕ) - 1, by omega⟩ : Fin (n + 1))
            (⟨(j : ℕ), by omega⟩ : Fin (n + 1))).trans s.2 = s.2 :=
          congrArg (fun q => q.1.2) hfix
        have h3 := congrArg (fun e : Equiv.Perm (Fin (n + 1)) =>
          e (⟨(j : ℕ) - 1, by omega⟩ : Fin (n + 1))) hv2
        simp only [Equiv.trans_apply, Equiv.swap_apply_left] at h3
        have h4 := s.2.injective h3
        have h5 : (j : ℕ) = (j : ℕ) - 1 := by simpa using h4
        omega
      · have hj : (j : ℕ) = n + 1 := by have := j.isLt; omega
        by_cases h : 0 < (s.1 (s.2 (Fin.last n)) : ℕ)
        · exfalso
          rw [pivot_last s j hj h] at hfix
          have hv : ((0 : Fin (n + 2)) : ℕ) = (j : ℕ) :=
            congrArg (fun q => (q.2 : ℕ)) hfix
          simp only [Fin.val_zero] at hv
          omega
        · exact Or.inr ⟨hj, by omega⟩
  · rintro (⟨hj0, hN⟩ | ⟨hj, hb⟩)
    · exact pivot_zero_fix s j hj0 (by omega)
    · exact pivot_last_fix s j hj (by omega)

/-- The facet opposite `j` survives the pivot: every vertex of it reappears as a
vertex of the pivoted simplex, off the pivoted deleted index. -/
theorem pivot_facet {n N : ℕ} (s : KS (n + 1) N) (j t : Fin (n + 2)) (ht : t ≠ j) :
    ∃ m : Fin (n + 2), m ≠ (pivot (s, j)).2 ∧
      kvert (pivot (s, j)).1 (m : ℕ) = kvert s (t : ℕ) := by
  have htj : (t : ℕ) ≠ (j : ℕ) := fun h => ht (Fin.ext h)
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
  · by_cases h : (s.1 (s.2 0) : ℕ) + 1 < N
    · rw [pivot_zero s j hj0 h]
      have htlt := t.isLt
      refine ⟨⟨(t : ℕ) - 1, by omega⟩, ?_, ?_⟩
      · refine Fin.ne_of_val_ne ?_
        show (t : ℕ) - 1 ≠ n + 1
        omega
      · have hkey : (t : ℕ) - 1 + 1 = (t : ℕ) := by omega
        show kvert (bumpUp s.1 (s.2 0) h, (rot n).trans s.2) ((t : ℕ) - 1) = kvert s (t : ℕ)
        rw [kvert_rot s h (show (t : ℕ) - 1 ≤ n by omega), hkey]
    · rw [pivot_zero_fix s j hj0 h]
      exact ⟨t, ht, rfl⟩
  · rcases Nat.lt_or_ge (j : ℕ) (n + 1) with hjlt | hjge
    · rw [pivot_mid s j hjpos (by omega)]
      exact ⟨t, ht, kvert_swap s hjpos (by omega) htj⟩
    · have hj : (j : ℕ) = n + 1 := by have := j.isLt; omega
      by_cases h : 0 < (s.1 (s.2 (Fin.last n)) : ℕ)
      · rw [pivot_last s j hj h]
        have htlt := t.isLt
        refine ⟨⟨(t : ℕ) + 1, by omega⟩, ?_, ?_⟩
        · refine Fin.ne_of_val_ne ?_
          show (t : ℕ) + 1 ≠ 0
          omega
        · have hkey : (t : ℕ) + 1 - 1 = (t : ℕ) := by omega
          show kvert (bumpDown s.1 (s.2 (Fin.last n)), (rot n).symm.trans s.2) ((t : ℕ) + 1)
            = kvert s (t : ℕ)
          rw [kvert_rot_symm s h (by omega) (by omega), hkey]
      · rw [pivot_last_fix s j hj h]
        exact ⟨t, ht, rfl⟩

/-! ## The door count of one simplex -/

/-- The doors of a labelled simplex: the vertices whose deletion leaves every
non-last label present among the remaining `n + 1` vertices. -/
def doorSet {n : ℕ} (L : Fin (n + 2) → Fin (n + 2)) : Finset (Fin (n + 2)) :=
  Finset.univ.filter fun j => ∀ i : Fin (n + 1), ∃ m, m ≠ j ∧ L m = i.castSucc

theorem mem_doorSet {n : ℕ} {L : Fin (n + 2) → Fin (n + 2)} {j : Fin (n + 2)} :
    j ∈ doorSet L ↔ ∀ i : Fin (n + 1), ∃ m, m ≠ j ∧ L m = i.castSucc := by
  simp [doorSet]

/-- Off a door, the labels are distinct and never the last one: `n + 1` vertices
carry `n + 1` distinct non-last labels. -/
theorem door_bij {n : ℕ} {L : Fin (n + 2) → Fin (n + 2)} {j : Fin (n + 2)}
    (hj : j ∈ doorSet L) :
    (∀ m, m ≠ j → L m ≠ Fin.last (n + 1)) ∧
      (∀ a b, a ≠ j → b ≠ j → L a = L b → a = b) := by
  classical
  have hex := mem_doorSet.mp hj
  choose g hgne hgL using hex
  have hginj : Function.Injective g := by
    intro i i' h
    have : (i : Fin (n + 1)).castSucc = (i' : Fin (n + 1)).castSucc := by
      rw [← hgL i, ← hgL i', h]
    exact Fin.castSucc_inj.mp this
  have hmaps : ∀ i : Fin (n + 1), g i ∈ Finset.univ.erase j := by
    intro i
    exact Finset.mem_erase.mpr ⟨hgne i, Finset.mem_univ _⟩
  have hcard : (Finset.univ.erase j).card = n + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    omega
  have himage : (Finset.univ.image g) = Finset.univ.erase j := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      exact hmaps i
    · rw [hcard, Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
  have hsurj : ∀ m, m ≠ j → ∃ i, g i = m := by
    intro m hm
    have : m ∈ Finset.univ.image g := by
      rw [himage]
      exact Finset.mem_erase.mpr ⟨hm, Finset.mem_univ _⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp this
    exact ⟨i, hi⟩
  constructor
  · intro m hm
    obtain ⟨i, rfl⟩ := hsurj m hm
    rw [hgL i]
    exact (Fin.castSucc_lt_last i).ne
  · intro a b ha hb hab
    obtain ⟨ia, rfl⟩ := hsurj a ha
    obtain ⟨ib, rfl⟩ := hsurj b hb
    rw [hgL ia, hgL ib] at hab
    exact congrArg g (Fin.castSucc_inj.mp hab)

/-- A door whose own label is the last one forces the labelling to be onto. -/
theorem surjective_of_door_last {n : ℕ} {L : Fin (n + 2) → Fin (n + 2)} {j : Fin (n + 2)}
    (hj : j ∈ doorSet L) (hL : L j = Fin.last (n + 1)) : Function.Surjective L := by
  intro k
  refine Fin.lastCases ?_ ?_ k
  · exact ⟨j, hL⟩
  · intro i
    obtain ⟨m, -, hm⟩ := mem_doorSet.mp hj i
    exact ⟨m, hm⟩

/-- Conversely, an onto labelling has a door: the vertex carrying the last label. -/
theorem door_last_of_surjective {n : ℕ} {L : Fin (n + 2) → Fin (n + 2)}
    (hL : Function.Surjective L) :
    ∃ j, j ∈ doorSet L ∧ L j = Fin.last (n + 1) := by
  classical
  have hinj : Function.Injective L := (Finite.injective_iff_surjective).mpr hL
  obtain ⟨j, hj⟩ := hL (Fin.last (n + 1))
  refine ⟨j, mem_doorSet.mpr fun i => ?_, hj⟩
  obtain ⟨m, hm⟩ := hL i.castSucc
  refine ⟨m, ?_, hm⟩
  intro hcon
  rw [hcon, hj] at hm
  exact (Fin.castSucc_lt_last i).ne hm.symm

/-- The other vertex carrying the same label as `j`, when there is one. -/
noncomputable def partner {n : ℕ} (L : Fin (n + 2) → Fin (n + 2)) (j : Fin (n + 2)) :
    Fin (n + 2) :=
  if h : ∃ m, m ≠ j ∧ L m = L j then h.choose else j

theorem partner_spec {n : ℕ} {L : Fin (n + 2) → Fin (n + 2)} {j : Fin (n + 2)}
    (hj : j ∈ doorSet L) (hL : L j ≠ Fin.last (n + 1)) :
    partner L j ≠ j ∧ L (partner L j) = L j := by
  have hex : ∃ m, m ≠ j ∧ L m = L j := by
    obtain ⟨i, hi⟩ := Fin.eq_castSucc_of_ne_last hL
    obtain ⟨m, hm, hml⟩ := mem_doorSet.mp hj i
    exact ⟨m, hm, by rw [hml, hi]⟩
  rw [partner, dif_pos hex]
  exact hex.choose_spec

theorem partner_mem {n : ℕ} {L : Fin (n + 2) → Fin (n + 2)} {j : Fin (n + 2)}
    (hj : j ∈ doorSet L) (hL : L j ≠ Fin.last (n + 1)) : partner L j ∈ doorSet L := by
  obtain ⟨hne, heq⟩ := partner_spec hj hL
  refine mem_doorSet.mpr fun i => ?_
  obtain ⟨m, hmj, hml⟩ := mem_doorSet.mp hj i
  by_cases hc : m = partner L j
  · exact ⟨j, Ne.symm hne, by rw [← heq, ← hc, hml]⟩
  · exact ⟨m, hc, hml⟩

theorem partner_partner {n : ℕ} {L : Fin (n + 2) → Fin (n + 2)} {j : Fin (n + 2)}
    (hj : j ∈ doorSet L) (hL : L j ≠ Fin.last (n + 1)) : partner L (partner L j) = j := by
  obtain ⟨hne, heq⟩ := partner_spec hj hL
  have hmdoor := partner_mem hj hL
  have hmL : L (partner L j) ≠ Fin.last (n + 1) := by rw [heq]; exact hL
  obtain ⟨hne2, heq2⟩ := partner_spec hmdoor hmL
  have hinj := (door_bij hmdoor).2
  exact hinj _ _ hne2 (fun hc => hne hc.symm) (by rw [heq2, heq])

/-- **The door count of one simplex.** A labelled simplex has an odd number of
doors exactly when it is fully labelled. -/
theorem odd_doorSet_iff {n : ℕ} (L : Fin (n + 2) → Fin (n + 2)) :
    Odd (doorSet L).card ↔ Function.Surjective L := by
  classical
  set D₁ := (doorSet L).filter fun j => L j = Fin.last (n + 1) with hD₁
  set D₀ := (doorSet L).filter fun j => ¬ (L j = Fin.last (n + 1)) with hD₀
  have hsplit : D₁.card + D₀.card = (doorSet L).card :=
    Finset.card_filter_add_card_filter_not (s := doorSet L)
      (p := fun j => L j = Fin.last (n + 1))
  have hD₀even : Even D₀.card := by
    refine even_card_of_involution D₀ (partner L) (fun a ha => ?_) (fun a ha => ?_)
      (fun a ha => ?_)
    · rw [hD₀, Finset.mem_filter] at ha ⊢
      refine ⟨partner_mem ha.1 ha.2, ?_⟩
      rw [(partner_spec ha.1 ha.2).2]
      exact ha.2
    · have ha' := Finset.mem_filter.mp ha
      exact partner_partner ha'.1 ha'.2
    · have ha' := Finset.mem_filter.mp ha
      exact (partner_spec ha'.1 ha'.2).1
  have hD₁le : D₁.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    obtain ⟨hadoor, haL⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbdoor, hbL⟩ := Finset.mem_filter.mp hb
    by_contra hne
    exact (door_bij hadoor).1 b (Ne.symm hne) hbL
  obtain ⟨c, hc⟩ := hD₀even
  constructor
  · intro hodd
    have hD₁ne : D₁.Nonempty := by
      rcases Finset.eq_empty_or_nonempty D₁ with he | hne
      · rw [he] at hsplit
        simp only [Finset.card_empty, Nat.zero_add] at hsplit
        rw [← hsplit] at hodd
        obtain ⟨d, hd⟩ := hodd
        omega
      · exact hne
    obtain ⟨j, hj⟩ := hD₁ne
    obtain ⟨hjdoor, hjL⟩ := Finset.mem_filter.mp hj
    exact surjective_of_door_last hjdoor hjL
  · intro hsurj
    obtain ⟨j, hjdoor, hjL⟩ := door_last_of_surjective hsurj
    have hj1 : j ∈ D₁ := Finset.mem_filter.mpr ⟨hjdoor, hjL⟩
    have hpos : 1 ≤ D₁.card := Finset.card_pos.mpr ⟨j, hj1⟩
    refine ⟨c, ?_⟩
    omega

/-! ## The parity sum over all simplices -/

/-- The labels carried by the vertices of a simplex. -/
def Lab {d N : ℕ} (ℓ : (Fin d → ℕ) → Fin (d + 1)) (s : KS d N) :
    Fin (d + 1) → Fin (d + 1) := fun j => ℓ (kvert s (j : ℕ))

/-- The number of fully labelled Kuhn simplices. -/
def fullCount {d : ℕ} (N : ℕ) (ℓ : (Fin d → ℕ) → Fin (d + 1)) : ℕ :=
  (Finset.univ.filter fun s : KS d N => Function.Surjective (Lab ℓ s)).card

/-- All doors of the triangulation, as `(simplex, deleted vertex)` pairs. -/
def Doors {n : ℕ} (N : ℕ) (ℓ : (Fin (n + 1) → ℕ) → Fin (n + 2)) :
    Finset (KS (n + 1) N × Fin (n + 2)) :=
  Finset.univ.filter fun p => p.2 ∈ doorSet (Lab ℓ p.1)

theorem mem_Doors {n N : ℕ} {ℓ : (Fin (n + 1) → ℕ) → Fin (n + 2)}
    {p : KS (n + 1) N × Fin (n + 2)} : p ∈ Doors N ℓ ↔ p.2 ∈ doorSet (Lab ℓ p.1) := by
  simp [Doors]

theorem pivot_mem_Doors {n N : ℕ} (ℓ : (Fin (n + 1) → ℕ) → Fin (n + 2))
    {p : KS (n + 1) N × Fin (n + 2)} (hp : p ∈ Doors N ℓ) : pivot p ∈ Doors N ℓ := by
  obtain ⟨s, j⟩ := p
  rw [mem_Doors] at hp ⊢
  refine mem_doorSet.mpr fun i => ?_
  obtain ⟨t, htj, htl⟩ := mem_doorSet.mp hp i
  obtain ⟨m, hm, hkv⟩ := pivot_facet s j t htj
  refine ⟨m, hm, ?_⟩
  show ℓ (kvert (pivot (s, j)).1 (m : ℕ)) = i.castSucc
  rw [hkv]
  exact htl

theorem Doors_fiber {n : ℕ} (N : ℕ) (ℓ : (Fin (n + 1) → ℕ) → Fin (n + 2)) (s : KS (n + 1) N) :
    (Doors N ℓ).filter (fun p => p.1 = s) = (doorSet (Lab ℓ s)).image (fun q => (s, q)) := by
  ext p
  obtain ⟨s', q⟩ := p
  simp only [Finset.mem_filter, mem_Doors, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨hq, rfl⟩
    exact ⟨q, hq, rfl, rfl⟩
  · rintro ⟨q', hq', rfl, rfl⟩
    exact ⟨hq', rfl⟩

theorem Doors_card {n : ℕ} (N : ℕ) (ℓ : (Fin (n + 1) → ℕ) → Fin (n + 2)) :
    (Doors N ℓ).card = ∑ s : KS (n + 1) N, (doorSet (Lab ℓ s)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun x _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Doors_fiber N ℓ s, Finset.card_image_of_injective _ (fun a b hab => by simpa using hab)]

theorem Doors_card_mod {n : ℕ} (N : ℕ) (ℓ : (Fin (n + 1) → ℕ) → Fin (n + 2)) :
    (Doors N ℓ).card % 2 = fullCount N ℓ % 2 := by
  classical
  have hterm : ∀ s : KS (n + 1) N, (doorSet (Lab ℓ s)).card % 2
      = if Function.Surjective (Lab ℓ s) then 1 else 0 := by
    intro s
    by_cases hs : Function.Surjective (Lab ℓ s)
    · rw [if_pos hs]
      exact Nat.odd_iff.mp ((odd_doorSet_iff (Lab ℓ s)).mpr hs)
    · rw [if_neg hs]
      have hno : ¬ Odd (doorSet (Lab ℓ s)).card := fun hc => hs ((odd_doorSet_iff _).mp hc)
      rw [Nat.odd_iff] at hno
      omega
  rw [Doors_card N, Finset.sum_nat_mod, Finset.sum_congr rfl (fun s _ => hterm s), fullCount,
    ← Finset.card_filter]

/-! ## Lifting the `n`-dimensional problem onto the top face -/

/-- Extend a grid point of the `n`-cube to the top face `x_n = N` of the
`(n+1)`-cube. -/
def extend {n : ℕ} (N : ℕ) (y : Fin n → ℕ) : Fin (n + 1) → ℕ :=
  fun i => if h : (i : ℕ) = n then N else y ⟨(i : ℕ), by have := i.isLt; omega⟩

theorem extend_last {n N : ℕ} (y : Fin n → ℕ) : extend N y (Fin.last n) = N := by
  simp only [extend]
  rw [dif_pos (Fin.val_last n)]

theorem extend_castSucc {n N : ℕ} (y : Fin n → ℕ) (i : Fin n) :
    extend N y i.castSucc = y i := by
  simp only [extend]
  rw [dif_neg (by have := i.isLt; simp; omega)]
  congr 1

theorem extend_le {n N : ℕ} {y : Fin n → ℕ} (hy : ∀ j, y j ≤ N) (i : Fin (n + 1)) :
    extend N y i ≤ N := by
  simp only [extend]
  split
  · exact le_rfl
  · exact hy _

/-- Lift a base corner of the `n`-cube to the top face. -/
def liftBase {n N : ℕ} (hN : 0 < N) (b : Fin n → Fin N) : Fin (n + 1) → Fin N :=
  fun i => if h : (i : ℕ) = n then ⟨N - 1, by omega⟩ else b ⟨(i : ℕ), by have := i.isLt; omega⟩

theorem liftBase_last {n N : ℕ} (hN : 0 < N) (b : Fin n → Fin N) :
    ((liftBase hN b (Fin.last n) : Fin N) : ℕ) = N - 1 := by
  simp only [liftBase]
  rw [dif_pos (Fin.val_last n)]

theorem liftBase_castSucc {n N : ℕ} (hN : 0 < N) (b : Fin n → Fin N) (i : Fin n) :
    liftBase hN b i.castSucc = b i := by
  simp only [liftBase]
  rw [dif_neg (by have := i.isLt; simp; omega)]
  congr 1

/-- The underlying map of the lifted order: direction `0` becomes the last
direction, and the rest keep `σ`'s order. -/
def liftFun {n : ℕ} (σ : Equiv.Perm (Fin n)) : Fin (n + 1) → Fin (n + 1) :=
  fun i => if h : (i : ℕ) = 0 then Fin.last n
    else (σ ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩).castSucc

theorem liftFun_of_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) {m : Fin (n + 1)} (h : (m : ℕ) = 0) :
    liftFun σ m = Fin.last n := by
  simp only [liftFun]
  rw [dif_pos h]

theorem liftFun_of_ne_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : Fin (n + 1)) (h : (m : ℕ) ≠ 0) :
    liftFun σ m = (σ ⟨(m : ℕ) - 1, by have := m.isLt; omega⟩).castSucc := by
  simp only [liftFun]
  rw [dif_neg h]

theorem liftFun_injective {n : ℕ} (σ : Equiv.Perm (Fin n)) : Function.Injective (liftFun σ) := by
  intro a b hab
  by_cases ha : (a : ℕ) = 0 <;> by_cases hb : (b : ℕ) = 0
  · exact Fin.ext (by omega)
  · rw [liftFun_of_zero σ ha, liftFun_of_ne_zero σ b hb] at hab
    exact absurd hab.symm (Fin.castSucc_lt_last _).ne
  · rw [liftFun_of_ne_zero σ a ha, liftFun_of_zero σ hb] at hab
    exact absurd hab (Fin.castSucc_lt_last _).ne
  · rw [liftFun_of_ne_zero σ a ha, liftFun_of_ne_zero σ b hb] at hab
    have h2 := σ.injective (Fin.castSucc_inj.mp hab)
    have h3 : (a : ℕ) - 1 = (b : ℕ) - 1 := congrArg Fin.val h2
    exact Fin.ext (by omega)

/-- Lift an order of the `n` lower directions to an order of all `n + 1` that
starts with the last direction. -/
noncomputable def liftPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (liftFun σ) (Finite.injective_iff_bijective.mp (liftFun_injective σ))

theorem liftPerm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin (n + 1)) :
    liftPerm σ i = liftFun σ i := rfl

theorem liftPerm_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) : liftPerm σ 0 = Fin.last n := by
  rw [liftPerm_apply, liftFun_of_zero σ (by simp)]

theorem liftPerm_symm_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (((liftPerm σ).symm i.castSucc : Fin (n + 1)) : ℕ) = ((σ.symm i : Fin n) : ℕ) + 1 := by
  have hlt : ((σ.symm i : Fin n) : ℕ) + 1 < n + 1 := by have := (σ.symm i).isLt; omega
  have hval : liftPerm σ ⟨((σ.symm i : Fin n) : ℕ) + 1, hlt⟩ = i.castSucc := by
    rw [liftPerm_apply, liftFun_of_ne_zero σ _ (by simp)]
    congr 1
    have : (⟨((σ.symm i : Fin n) : ℕ) + 1 - 1, by omega⟩ : Fin n) = σ.symm i := Fin.ext (by simp)
    rw [this, Equiv.apply_symm_apply]
  rw [← hval, Equiv.symm_apply_apply]

theorem liftPerm_injective {n : ℕ} : Function.Injective (liftPerm (n := n)) := by
  intro σ τ hst
  refine Equiv.ext fun i => ?_
  have hlt : ((i : ℕ)) + 1 < n + 1 := by have := i.isLt; omega
  have h := congrArg (fun e : Equiv.Perm (Fin (n + 1)) => e ⟨(i : ℕ) + 1, hlt⟩) hst
  simp only [liftPerm_apply] at h
  rw [liftFun_of_ne_zero σ _ (by simp), liftFun_of_ne_zero τ _ (by simp)] at h
  have := Fin.castSucc_inj.mp h
  rwa [show (⟨(i : ℕ) + 1 - 1, by omega⟩ : Fin n) = i from Fin.ext (by simp)] at this

/-- Every order starting with the last direction is a lift. -/
theorem exists_liftPerm {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (h0 : π 0 = Fin.last n) :
    ∃ σ : Equiv.Perm (Fin n), liftPerm σ = π := by
  have hne : ∀ i : Fin n, π ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩ ≠ Fin.last n := by
    intro i hcon
    have := π.injective (hcon.trans h0.symm)
    have := congrArg Fin.val this
    simp at this
  classical
  set f : Fin n → Fin n := fun i => (π ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩).castPred (hne i)
    with hf
  have hinj : Function.Injective f := by
    intro a b hab
    rw [hf] at hab
    simp only at hab
    have h1 : π ⟨(a : ℕ) + 1, by have := a.isLt; omega⟩
        = π ⟨(b : ℕ) + 1, by have := b.isLt; omega⟩ := by
      have := congrArg Fin.castSucc hab
      rwa [Fin.castSucc_castPred, Fin.castSucc_castPred] at this
    have h2 := congrArg Fin.val (π.injective h1)
    exact Fin.ext (by simpa using h2)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), Equiv.ext fun m => ?_⟩
  rw [liftPerm_apply]
  by_cases hm : (m : ℕ) = 0
  · rw [liftFun_of_zero _ hm, ← h0]
    congr 1
    exact (Fin.ext (by simpa using hm)).symm
  · rw [liftFun_of_ne_zero _ m hm]
    show (f ⟨(m : ℕ) - 1, _⟩).castSucc = π m
    rw [hf]
    simp only
    rw [Fin.castSucc_castPred]
    congr 1
    exact Fin.ext (by simp; omega)

theorem kvert_lift {n N : ℕ} (hN : 0 < N) (q : KS n N) (m : ℕ) :
    kvert ((liftBase hN q.1, liftPerm q.2) : KS (n + 1) N) (m + 1) = extend N (kvert q m) := by
  funext i
  by_cases hi : i = Fin.last n
  · subst hi
    have hsymm : ((liftPerm q.2).symm (Fin.last n) : Fin (n + 1)) = 0 := by
      rw [← liftPerm_zero q.2, Equiv.symm_apply_apply]
    rw [kvert_apply, extend_last]
    show ((liftBase hN q.1 (Fin.last n) : Fin N) : ℕ)
      + (if (((liftPerm q.2).symm (Fin.last n) : Fin (n + 1)) : ℕ) < m + 1 then 1 else 0) = N
    rw [hsymm, liftBase_last, if_pos (by simp)]
    omega
  · obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last hi
    rw [kvert_apply, extend_castSucc, kvert_apply]
    show ((liftBase hN q.1 i'.castSucc : Fin N) : ℕ)
        + (if (((liftPerm q.2).symm i'.castSucc : Fin (n + 1)) : ℕ) < m + 1 then 1 else 0)
      = ((q.1 i' : Fin N) : ℕ) + (if ((q.2.symm i' : Fin n) : ℕ) < m then 1 else 0)
    rw [liftBase_castSucc, liftPerm_symm_castSucc]
    congr 1
    by_cases hc : ((q.2.symm i' : Fin n) : ℕ) < m
    · rw [if_pos (by omega), if_pos hc]
    · rw [if_neg (by omega), if_neg hc]

/-- The labelling induced on the top face `x_n = N`. -/
def lowerLabel {n : ℕ} (N : ℕ) (ℓ : (Fin (n + 1) → ℕ) → Fin (n + 2)) (y : Fin n → ℕ) :
    Fin (n + 1) :=
  if h : ℓ (extend N y) = Fin.last (n + 1) then 0 else (ℓ (extend N y)).castPred h

theorem lowerLabel_castSucc {n N : ℕ} (ℓ : (Fin (n + 1) → ℕ) → Fin (n + 2))
    (hhigh : ∀ x : Fin (n + 1) → ℕ, (∀ j, x j ≤ N) → ∀ i : Fin (n + 1), x i = N →
      ℓ x ≤ i.castSucc)
    {y : Fin n → ℕ} (hy : ∀ j, y j ≤ N) :
    (lowerLabel N ℓ y).castSucc = ℓ (extend N y) := by
  have hb := hhigh (extend N y) (extend_le hy) (Fin.last n) (extend_last y)
  have hne : ℓ (extend N y) ≠ Fin.last (n + 1) := by
    intro hcon
    have hlt := lt_of_le_of_lt hb (Fin.castSucc_lt_last (Fin.last n))
    rw [hcon] at hlt
    exact lt_irrefl _ hlt
  rw [lowerLabel, dif_neg hne, Fin.castSucc_castPred]

theorem lowerLabel_low {n N : ℕ} (ℓ : (Fin (n + 1) → ℕ) → Fin (n + 2))
    (hlow : ∀ x : Fin (n + 1) → ℕ, (∀ j, x j ≤ N) → ∀ i : Fin (n + 1), x i = 0 →
      ℓ x ≠ i.castSucc)
    (hhigh : ∀ x : Fin (n + 1) → ℕ, (∀ j, x j ≤ N) → ∀ i : Fin (n + 1), x i = N →
      ℓ x ≤ i.castSucc)
    (y : Fin n → ℕ) (hy : ∀ j, y j ≤ N) (i : Fin n) (hyi : y i = 0) :
    lowerLabel N ℓ y ≠ i.castSucc := by
  intro hcon
  refine hlow (extend N y) (extend_le hy) i.castSucc ?_ ?_
  · rw [extend_castSucc]; exact hyi
  · rw [← lowerLabel_castSucc ℓ hhigh hy, hcon]

theorem lowerLabel_high {n N : ℕ} (ℓ : (Fin (n + 1) → ℕ) → Fin (n + 2))
    (hhigh : ∀ x : Fin (n + 1) → ℕ, (∀ j, x j ≤ N) → ∀ i : Fin (n + 1), x i = N →
      ℓ x ≤ i.castSucc)
    (y : Fin n → ℕ) (hy : ∀ j, y j ≤ N) (i : Fin n) (hyi : y i = N) :
    lowerLabel N ℓ y ≤ i.castSucc := by
  have hb := hhigh (extend N y) (extend_le hy) i.castSucc (by rw [extend_castSucc]; exact hyi)
  rw [← lowerLabel_castSucc ℓ hhigh hy] at hb
  exact Fin.castSucc_le_castSucc_iff.mp hb

theorem Lab_lift {n N : ℕ} (hN : 0 < N) (ℓ : (Fin (n + 1) → ℕ) → Fin (n + 2))
    (hhigh : ∀ x : Fin (n + 1) → ℕ, (∀ j, x j ≤ N) → ∀ i : Fin (n + 1), x i = N →
      ℓ x ≤ i.castSucc)
    (q : KS n N) (k : Fin (n + 1)) :
    Lab ℓ ((liftBase hN q.1, liftPerm q.2) : KS (n + 1) N)
        ⟨(k : ℕ) + 1, by have := k.isLt; omega⟩
      = (Lab (lowerLabel N ℓ) q k).castSucc := by
  show ℓ (kvert ((liftBase hN q.1, liftPerm q.2) : KS (n + 1) N) ((k : ℕ) + 1)) = _
  rw [kvert_lift hN q (k : ℕ)]
  exact (lowerLabel_castSucc ℓ hhigh (fun j => kvert_le q (k : ℕ) j)).symm

theorem lift_door_iff {n N : ℕ} (hN : 0 < N) (ℓ : (Fin (n + 1) → ℕ) → Fin (n + 2))
    (hhigh : ∀ x : Fin (n + 1) → ℕ, (∀ j, x j ≤ N) → ∀ i : Fin (n + 1), x i = N →
      ℓ x ≤ i.castSucc)
    (q : KS n N) :
    (0 : Fin (n + 2)) ∈ doorSet (Lab ℓ ((liftBase hN q.1, liftPerm q.2) : KS (n + 1) N))
      ↔ Function.Surjective (Lab (lowerLabel N ℓ) q) := by
  constructor
  · intro hdoor i
    obtain ⟨m, hm0, hml⟩ := mem_doorSet.mp hdoor i
    have hmne : (m : ℕ) ≠ 0 := fun h => hm0 (Fin.ext (by simpa using h))
    have hmlt := m.isLt
    refine ⟨⟨(m : ℕ) - 1, by omega⟩, ?_⟩
    have hmeq : m = (⟨((⟨(m : ℕ) - 1, by omega⟩ : Fin (n + 1)) : ℕ) + 1, by omega⟩ :
        Fin (n + 2)) := Fin.ext (by simp; omega)
    rw [hmeq, Lab_lift hN ℓ hhigh q] at hml
    exact Fin.castSucc_inj.mp hml
  · intro hsurj
    refine mem_doorSet.mpr fun i => ?_
    obtain ⟨k, hk⟩ := hsurj i
    have hlt : (k : ℕ) + 1 < n + 2 := by have := k.isLt; omega
    refine ⟨⟨(k : ℕ) + 1, hlt⟩, ?_, ?_⟩
    · refine Fin.ne_of_val_ne ?_
      show (k : ℕ) + 1 ≠ 0
      omega
    · rw [Lab_lift hN ℓ hhigh q, hk]

/-! ## The boundary doors and the induction on dimension -/

theorem no_last_boundary_door {n N : ℕ} (ℓ : (Fin (n + 1) → ℕ) → Fin (n + 2))
    (hlow : ∀ x : Fin (n + 1) → ℕ, (∀ j, x j ≤ N) → ∀ i : Fin (n + 1), x i = 0 →
      ℓ x ≠ i.castSucc)
    (s : KS (n + 1) N) (j : Fin (n + 2)) (hj : (j : ℕ) = n + 1)
    (hb : (s.1 (s.2 (Fin.last n)) : ℕ) = 0) (hd : j ∈ doorSet (Lab ℓ s)) : False := by
  obtain ⟨t, htj, htl⟩ := mem_doorSet.mp hd (s.2 (Fin.last n))
  have h1 : (t : ℕ) ≠ (j : ℕ) := fun h => htj (Fin.ext h)
  have htlt := t.isLt
  have hcoord : kvert s (t : ℕ) (s.2 (Fin.last n)) = 0 := by
    rw [kvert_apply, Equiv.symm_apply_apply, hb,
      if_neg (by simp only [Fin.val_last]; omega)]
  exact hlow (kvert s (t : ℕ)) (kvert_le s (t : ℕ)) (s.2 (Fin.last n)) hcoord htl

theorem zero_boundary_dir {n N : ℕ} (ℓ : (Fin (n + 1) → ℕ) → Fin (n + 2))
    (hhigh : ∀ x : Fin (n + 1) → ℕ, (∀ j, x j ≤ N) → ∀ i : Fin (n + 1), x i = N →
      ℓ x ≤ i.castSucc)
    (s : KS (n + 1) N) (j : Fin (n + 2)) (hj : (j : ℕ) = 0)
    (hb : (s.1 (s.2 0) : ℕ) + 1 = N) (hd : j ∈ doorSet (Lab ℓ s)) : s.2 0 = Fin.last n := by
  obtain ⟨t, htj, htl⟩ := mem_doorSet.mp hd (Fin.last n)
  have h1 : (t : ℕ) ≠ (j : ℕ) := fun h => htj (Fin.ext h)
  have hcoord : kvert s (t : ℕ) (s.2 0) = N := by
    rw [kvert_apply, Equiv.symm_apply_apply, if_pos (by simp only [Fin.val_zero]; omega)]
    omega
  have hle := hhigh (kvert s (t : ℕ)) (kvert_le s (t : ℕ)) (s.2 0) hcoord
  have htl' : ℓ (kvert s (t : ℕ)) = (Fin.last n).castSucc := htl
  rw [htl'] at hle
  exact le_antisymm (Fin.le_last _) (Fin.castSucc_le_castSucc_iff.mp hle)

/-- The boundary door attached to an `n`-dimensional simplex on the top face. -/
noncomputable def upDoor {n N : ℕ} (hN : 0 < N) (q : KS n N) : KS (n + 1) N × Fin (n + 2) :=
  ((liftBase hN q.1, liftPerm q.2), 0)

theorem upDoor_injective {n N : ℕ} (hN : 0 < N) :
    Function.Injective (upDoor hN (n := n)) := by
  intro a b hab
  have h1 : liftBase hN a.1 = liftBase hN b.1 := congrArg (fun p => p.1.1) hab
  have h2 : liftPerm a.2 = liftPerm b.2 := congrArg (fun p => p.1.2) hab
  refine Prod.ext ?_ (liftPerm_injective h2)
  funext i
  have h3 := congrArg (fun f => f i.castSucc) h1
  simpa [liftBase_castSucc] using h3

theorem upDoor_fixed {n N : ℕ} (hN : 0 < N) (q : KS n N) :
    pivot (upDoor hN q) = upDoor hN q := by
  simp only [upDoor]
  refine (pivot_eq_self_iff _ _).mpr (Or.inl ⟨by simp, ?_⟩)
  show ((liftBase hN q.1 (liftPerm q.2 0) : Fin N) : ℕ) + 1 = N
  rw [liftPerm_zero, liftBase_last]
  omega

theorem bdDoors_eq {n N : ℕ} (hN : 0 < N) (ℓ : (Fin (n + 1) → ℕ) → Fin (n + 2))
    (hlow : ∀ x : Fin (n + 1) → ℕ, (∀ j, x j ≤ N) → ∀ i : Fin (n + 1), x i = 0 →
      ℓ x ≠ i.castSucc)
    (hhigh : ∀ x : Fin (n + 1) → ℕ, (∀ j, x j ≤ N) → ∀ i : Fin (n + 1), x i = N →
      ℓ x ≤ i.castSucc) :
    (Doors N ℓ).filter (fun p => pivot p = p)
      = (Finset.univ.filter fun q : KS n N =>
          Function.Surjective (Lab (lowerLabel N ℓ) q)).image (upDoor hN) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, mem_Doors]
  constructor
  · rintro ⟨hdoor, hfix⟩
    obtain ⟨s, j⟩ := p
    rcases (pivot_eq_self_iff s j).mp hfix with ⟨hj0, hbN⟩ | ⟨hj, hb0⟩
    · have hjeq : j = 0 := Fin.ext (by simpa using hj0)
      subst hjeq
      have hdir : s.2 0 = Fin.last n := zero_boundary_dir ℓ hhigh s 0 hj0 hbN hdoor
      obtain ⟨σ, hσ⟩ := exists_liftPerm s.2 hdir
      rw [hdir] at hbN
      have hbase : liftBase hN (fun i => s.1 i.castSucc) = s.1 := by
        funext i
        by_cases hi : i = Fin.last n
        · subst hi
          refine Fin.ext ?_
          rw [liftBase_last]
          omega
        · obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last hi
          rw [liftBase_castSucc]
      have hs : ((liftBase hN (fun i => s.1 i.castSucc), liftPerm σ) : KS (n + 1) N) = s := by
        rw [hbase, hσ]
      refine ⟨(fun i => s.1 i.castSucc, σ), ?_, ?_⟩
      · refine (lift_door_iff hN ℓ hhigh _).mp ?_
        show (0 : Fin (n + 2)) ∈ doorSet
          (Lab ℓ ((liftBase hN (fun i => s.1 i.castSucc), liftPerm σ) : KS (n + 1) N))
        rw [hs]
        exact hdoor
      · show ((liftBase hN (fun i => s.1 i.castSucc), liftPerm σ), (0 : Fin (n + 2))) = (s, _)
        rw [hs]
    · exact (no_last_boundary_door ℓ hlow s j hj hb0 hdoor).elim
  · rintro ⟨q, hq, rfl⟩
    refine ⟨?_, upDoor_fixed hN q⟩
    show (0 : Fin (n + 2)) ∈ doorSet (Lab ℓ ((liftBase hN q.1, liftPerm q.2) : KS (n + 1) N))
    exact (lift_door_iff hN ℓ hhigh q).mpr hq

theorem bdDoors_card {n N : ℕ} (hN : 0 < N) (ℓ : (Fin (n + 1) → ℕ) → Fin (n + 2))
    (hlow : ∀ x : Fin (n + 1) → ℕ, (∀ j, x j ≤ N) → ∀ i : Fin (n + 1), x i = 0 →
      ℓ x ≠ i.castSucc)
    (hhigh : ∀ x : Fin (n + 1) → ℕ, (∀ j, x j ≤ N) → ∀ i : Fin (n + 1), x i = N →
      ℓ x ≤ i.castSucc) :
    ((Doors N ℓ).filter (fun p => pivot p = p)).card = fullCount N (lowerLabel N ℓ) := by
  rw [bdDoors_eq hN ℓ hlow hhigh, Finset.card_image_of_injective _ (upDoor_injective hN),
    fullCount]

/-- **Sperner's lemma for the Kuhn triangulation, in counting form.** -/
theorem kuhn_odd (d : ℕ) : ∀ N : ℕ, 0 < N → ∀ ℓ : (Fin d → ℕ) → Fin (d + 1),
    (∀ x, (∀ j, x j ≤ N) → ∀ i : Fin d, x i = 0 → ℓ x ≠ i.castSucc) →
    (∀ x, (∀ j, x j ≤ N) → ∀ i : Fin d, x i = N → ℓ x ≤ i.castSucc) →
    Odd (fullCount N ℓ) := by
  induction d with
  | zero =>
    intro N hN ℓ _ _
    have huniv : (Finset.univ.filter fun s : KS 0 N => Function.Surjective (Lab ℓ s))
        = Finset.univ := by
      refine Finset.filter_true_of_mem fun s _ => ?_
      intro k
      refine ⟨0, Fin.ext ?_⟩
      have h1 := (Lab ℓ s 0).isLt
      have h2 := k.isLt
      omega
    have hcard : (Finset.univ : Finset (KS 0 N)).card = 1 := by
      rw [Finset.card_univ]
      simp
    rw [fullCount, huniv, hcard]
    exact odd_one
  | succ n ih =>
    intro N hN ℓ hlow hhigh
    have h1 : (Doors N ℓ).card % 2 = fullCount N ℓ % 2 := Doors_card_mod N ℓ
    have h2 : (Doors N ℓ).card % 2 = ((Doors N ℓ).filter fun p => pivot p = p).card % 2 :=
      card_modEq_card_fixed _ pivot (fun a ha => pivot_mem_Doors ℓ ha) (fun a _ => pivot_pivot a)
    have h3 := bdDoors_card hN ℓ hlow hhigh
    have h4 := ih N hN (lowerLabel N ℓ) (fun y hy i hyi => lowerLabel_low ℓ hlow hhigh y hy i hyi)
      (fun y hy i hyi => lowerLabel_high ℓ hhigh y hy i hyi)
    rw [Nat.odd_iff] at h4 ⊢
    omega

/-- **Sperner's lemma for the Kuhn triangulation**, in the form used for the
Poincaré–Miranda theorem in `CubeZeros.lean`. -/
theorem kuhnSperner (n : ℕ) : KuhnSperner n := by
  intro N hN ℓ hlow hhigh
  have hodd := kuhn_odd n N hN ℓ hlow hhigh
  have hpos : 0 < fullCount N ℓ := by
    rw [Nat.odd_iff] at hodd
    omega
  rw [fullCount] at hpos
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
  have hsurj : Function.Surjective (Lab ℓ s) := (Finset.mem_filter.mp hs).2
  refine ⟨fun i => ((s.1 i : Fin N) : ℕ), s.2, fun i => ?_, fun k => ?_⟩
  · show ((s.1 i : Fin N) : ℕ) + 1 ≤ N
    have := (s.1 i).isLt
    omega
  · obtain ⟨j, hj⟩ := hsurj k
    exact ⟨j, hj⟩

/-- Poincaré–Miranda on `[-1,1]^n`, unconditionally. -/
theorem poincareMiranda_fin (n : ℕ) : PoincareMiranda (Fin n) :=
  poincareMiranda_of_kuhnSperner (kuhnSperner n)

end AFEquality.Cubical
