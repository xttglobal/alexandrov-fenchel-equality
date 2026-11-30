/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Body
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-! Support functions of compact convex bodies, including lower-dimensional ones.
Continuous real linear functionals represent support directions. -/

namespace AFEquality

open Set
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def support (K : ConvexBody E) (u : E →L[ℝ] ℝ) : ℝ :=
  sSup (u '' (K : Set E))

theorem le_support (K : ConvexBody E) (u : E →L[ℝ] ℝ) {x : E} (hx : x ∈ K) :
    u x ≤ support K u :=
  le_csSup (K.isCompact.bddAbove_image u.continuous.continuousOn) ⟨x, hx, rfl⟩

theorem support_le (K : ConvexBody E) (u : E →L[ℝ] ℝ) {b : ℝ} :
    support K u ≤ b ↔ ∀ x ∈ K, u x ≤ b := by
  refine ⟨fun h x hx => (le_support K u hx).trans h, fun h => ?_⟩
  apply csSup_le (K.nonempty.image u)
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

theorem support_attained (K : ConvexBody E) (u : E →L[ℝ] ℝ) :
    ∃ x ∈ K, u x = support K u := by
  obtain ⟨x, hx, hmax⟩ := K.isCompact.exists_isMaxOn K.nonempty u.continuous.continuousOn
  exact ⟨x, hx, le_antisymm (le_support K u hx) ((support_le K u).2 hmax)⟩

/-- The support function converts the Minkowski sums in Theorem 1 into addition. -/
theorem support_add (K L : ConvexBody E) (u : E →L[ℝ] ℝ) :
    support (K + L) u = support K u + support L u := by
  apply le_antisymm
  · apply (support_le _ _).2
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [map_add]
    exact add_le_add (le_support K u hx) (le_support L u hy)
  · obtain ⟨x, hx, hK⟩ := support_attained K u
    obtain ⟨y, hy, hL⟩ := support_attained L u
    rw [← hK, ← hL, ← map_add]
    exact le_support _ u (Set.add_mem_add hx hy)

/-- Testing every supporting direction recovers membership in the body. -/
theorem mem_iff_le_support (K : ConvexBody E) (x : E) :
    x ∈ K ↔ ∀ u : E →L[ℝ] ℝ, u x ≤ support K u := by
  refine ⟨fun hx u => le_support K u hx, fun hall => ?_⟩
  by_contra hx
  obtain ⟨u, b, hK, hbx⟩ := geometric_hahn_banach_closed_point K.convex K.isCompact.isClosed hx
  exact hbx.not_ge <| (hall u).trans <| (support_le K u).2 fun y hy => (hK y hy).le

theorem support_injective : Function.Injective (support (E := E)) := by
  intro K L h
  apply SetLike.ext
  intro x
  rw [mem_iff_le_support, mem_iff_le_support, h]

end AFEquality
