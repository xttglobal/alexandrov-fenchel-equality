/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.Geometry
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! Subadditivity on independent pairs suffices in Euclidean dimension at least two. -/

noncomputable section
namespace AFEquality

theorem subadditive_of_independent_pairs {m : ℕ} (f : Space (m+2) → ℝ)
    (hom : ∀ (a : ℝ), 0 ≤ a → ∀ x, f (a • x) = a * f x)
    (ind : ∀ x y, LinearIndependent ℝ ![x,y] → f (x+y) ≤ f x + f y)
    (x y : Space (m+2)) : f (x+y) ≤ f x + f y := by
  have f0 : f 0 = 0 := by simpa using hom 0 le_rfl 0
  by_cases hx : x = 0
  · simp [hx,f0]
  by_cases hi : LinearIndependent ℝ ![x,y]
  · exact ind _ _ hi
  obtain ⟨z,hz⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R:=ℝ) (M:=Space (m+2))
    (by simp) hx
  have A := ind x z hz
  have nz : LinearIndependent ℝ ![-x,x+z] := by simpa only
    [LinearIndependent.pair_neg_left_iff,LinearIndependent.pair_add_right_iff] using hz
  have B := ind (-x) (x+z) nz
  rw [neg_add_cancel_left] at B
  have width : 0 ≤ f x + f (-x) := by linarith
  obtain ⟨r,hr⟩ : ∃ r : ℝ, r • x = y := by
    by_contra! h
    exact hi ((LinearIndependent.pair_iff' hx).mpr h)
  subst y
  rw [← show (1+r) • x = x+r • x by rw [add_smul,one_smul]]
  by_cases rp : 0 ≤ r
  · rw [hom _ (by linarith) _,hom _ rp _]
    exact le_of_eq (by ring)
  have negHom (a : ℝ) (ha : a ≤ 0) : f (a • x) = (-a)*f (-x) := by
    rw [← hom _ (neg_nonneg.mpr ha) _,neg_smul,smul_neg,neg_neg]
  rw [negHom _ (le_of_not_ge rp)]
  by_cases sp : 0 ≤ 1+r
  · rw [hom _ sp _]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge rp) width]
  · rw [negHom _ (le_of_not_ge sp)]
    linarith

end AFEquality
