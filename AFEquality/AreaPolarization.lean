/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.UpperAreaComparison
import AFEquality.DeficientSupport
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Multilinear.Basic

/-! Polarization of a symmetric additive scalar test. Missing indices cancel
over their Boolean lattice, and the surviving index assignments are permutations. -/

noncomputable section
namespace AFEquality
open Finset Function MeasureTheory
open scoped NNReal

private theorem polarization_coefficient {n : ℕ} (g : Fin n → Fin n) :
    (∑ I : Finset (Fin n), if ∀ j, g j ∈ I then (-1 : ℝ)^(n-I.card) else 0) =
      if Bijective g then 1 else 0 := by
  classical
  let A := (univ.image g)ᶜ
  let e : Equiv.Perm (Finset (Fin n)) := ⟨Compl.compl,Compl.compl,compl_compl,compl_compl⟩
  have re (J : Finset (Fin n)) : (∀ j, g j ∈ Jᶜ) ↔ J ⊆ A := by
    constructor
    · intro h x hx
      apply mem_compl.mpr
      rintro hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact mem_compl.mp (h j) hx
    · intro h j
      apply mem_compl.mpr
      exact fun hj => mem_compl.mp (h hj) (mem_image_of_mem g (mem_univ j))
  have exhausted : A = ∅ ↔ Bijective g := by
    rw [← Finite.surjective_iff_bijective]
    constructor
    · intro h x
      have hx : x ∈ univ.image g := by
        by_contra hn
        have := mem_compl.mpr hn
        exact (notMem_empty x) (h ▸ (show x ∈ A from this))
      simpa using hx
    · intro h
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨j,rfl⟩ := h x
      exact mem_compl.mp hx (mem_image_of_mem g (mem_univ j))
  let sign (I : Finset (Fin n)) : ℝ := if ∀ j, g j ∈ I then (-1 : ℝ)^(n-I.card) else 0
  change ∑ I, sign I = _
  calc
    _ = ∑ J, sign (e J) := (Equiv.sum_comp e sign).symm
    _ = ∑ J : Finset (Fin n), if J ∈ A.powerset then (-1 : ℝ)^J.card else 0 := by
      apply sum_congr rfl
      intro J _
      have card : n - Jᶜ.card = J.card := by
        rw [card_compl,Fintype.card_fin,Nat.sub_sub_self (J.card_le_univ.trans_eq (Fintype.card_fin n))]
      simp only [sign,show e J = Jᶜ from rfl,re,card,mem_powerset]
    _ = ∑ J ∈ A.powerset, (-1 : ℝ)^J.card := by
      rw [← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext J
      simp only [mem_filter,mem_univ,true_and]
    _ = _ := by
      have h := Finset.sum_powerset_neg_one_pow_card (x := A)
      by_cases hb : Bijective g
      · rw [if_pos hb]
        rw [if_pos (exhausted.mpr hb)] at h
        exact_mod_cast h
      · rw [if_neg hb]
        rw [if_neg (fun he => hb (exhausted.mp he))] at h
        exact_mod_cast h

/-- Diagonal polarization for symmetric tests on a commutative additive monoid. -/
theorem symmetric_additive_polarization {n : ℕ} {M : Type*} [AddCommMonoid M]
    (F : (Fin n → M) → ℝ)
    (add : ∀ D i A B, F (update D i (A+B)) = F (update D i A) + F (update D i B))
    (sym : ∀ D (e : Equiv.Perm (Fin n)), F (D ∘ e) = F D) (D : Fin n → M) :
    (∑ I : Finset (Fin n), (-1 : ℝ)^(n-I.card) * F (fun _ => ∑ i ∈ I, D i)) =
      (n.factorial : ℝ) * F D := by
  classical
  let f : MultilinearMap ℕ (fun _ : Fin n => M) ℝ := MultilinearMap.mk' F add (by
    intro a i k x
    induction k with
    | zero =>
      have h := add a i 0 0
      simp only [add_zero] at h
      simp only [zero_smul]
      linarith
    | succ k ih => rw [succ_nsmul,add,ih,succ_nsmul])
  let val (g : Fin n → Fin n) := F (D ∘ g)
  let coeff (I : Finset (Fin n)) (g : Fin n → Fin n) : ℝ :=
    if ∀ j, g j ∈ I then (-1 : ℝ)^(n-I.card) else 0
  have expand (I : Finset (Fin n)) : (-1 : ℝ)^(n-I.card) * F (fun _ => ∑ i ∈ I, D i) =
      ∑ g, coeff I g * val g := by
    change _ * f (fun _ => ∑ i ∈ I, D i) = _
    rw [f.map_sum_finset (fun _ j => D j) (fun _ => I),mul_sum]
    let S := Fintype.piFinset (fun _ : Fin n => I)
    have hS : univ.filter (fun g : Fin n → Fin n => ∀ j, g j ∈ I) = S := by
      ext g
      simp [S,Fintype.mem_piFinset]
    simp only [coeff,ite_mul,zero_mul,← sum_filter,hS]
    rfl
  simp_rw [expand]
  rw [sum_comm]
  simp_rw [← sum_mul]
  have term (g : Fin n → Fin n) :
      (∑ I, coeff I g) * val g = if Bijective g then F D else 0 := by
    rw [show (∑ I, coeff I g) = _ from polarization_coefficient g]
    by_cases h : Bijective g
    · simp only [if_pos h,one_mul]
      exact sym D (Equiv.ofBijective g h)
    · simp only [if_neg h,zero_mul]
  simp_rw [term]
  rw [← sum_filter,sum_const,nsmul_eq_mul,← Fintype.card_subtype,
    Fintype.card_congr (Equiv.bijectiveEquiv (α := Fin n) (β := Fin n)),Fintype.card_perm,Fintype.card_fin]

end AFEquality
