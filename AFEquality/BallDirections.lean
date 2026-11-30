/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.Geometry
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! The ball drops out of the extreme-direction condition. -/

noncomputable section

namespace AFEquality

open Set
open scoped RealInnerProductSpace

variable {n m : ℕ}

theorem mem_faceNormalCone_iff (K : Body n) (u w : Space n) :
    w ∈ faceNormalCone K u ↔ ∀ x ∈ exposedFace K u, ∀ y ∈ K, ⟪w,y⟫ ≤ ⟪w,x⟫ := by
  constructor
  · intro hw x hx y hy
    rw [(hw hx).2]
    exact le_support K (innerSL ℝ w) hy
  · intro h x hx
    exact ⟨hx.1, le_antisymm (le_support K (innerSL ℝ w) hx.1)
      ((support_le K _).mpr (h x hx))⟩

theorem convex_faceNormalCone (K : Body n) (u : Space n) : Convex ℝ (faceNormalCone K u) := by
  intro w hw v hv a b ha hb _
  rw [mem_faceNormalCone_iff] at hw hv ⊢
  intro x hx y hy
  simp only [inner_add_left, real_inner_smul_left]
  exact add_le_add (mul_le_mul_of_nonneg_left (hw x hx y hy) ha)
    (mul_le_mul_of_nonneg_left (hv x hx y hy) hb)

theorem touchingCone_subset_normalCone (K : Body n) (u : Space n) :
    touchingCone K u ⊆ faceNormalCone K u :=
  fun _ hw => hw _ ⟨convex_faceNormalCone K u, IsExtreme.rfl, Subset.rfl⟩

theorem h_ball (w : Space n) : h (ballBody n) w = ‖w‖ := by
  by_cases hw : w = 0
  · subst w
    apply le_antisymm
    · exact (support_le _ _).mpr fun x _ => by simp
    · simpa [h] using le_support (ballBody n) (innerSL ℝ (0 : Space n))
        (Metric.mem_closedBall_self (x := (0 : Space n)) zero_le_one)
  have hp := norm_pos_iff.mpr hw
  have hy : ‖‖w‖⁻¹ • w‖ = 1 := by simp [norm_smul, hp.ne']
  apply le_antisymm
  · apply (support_le _ _).mpr
    intro x hx
    have hx' : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    exact (real_inner_le_norm w x).trans (by simpa using mul_le_mul_of_nonneg_left hx' (norm_nonneg w))
  · have hm : ‖w‖⁻¹ • w ∈ ballBody n := mem_closedBall_zero_iff.mpr hy.le
    have hle := le_support (ballBody n) (innerSL ℝ w) hm
    change ⟪w, ‖w‖⁻¹ • w⟫ ≤ h (ballBody n) w at hle
    rwa [real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
      ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul] at hle

theorem span_touchingCone_ball_add (K : Body n) (u : Sphere n) :
    Submodule.span ℝ (touchingCone (ballBody n + K) u.val) = ℝ ∙ u.val := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro w hw
    obtain ⟨x,hx⟩ := exposedFace_nonempty K u.val
    have hnorm : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
    have hux : u.val+x ∈ exposedFace (ballBody n+K) u.val :=
      ⟨Set.add_mem_add (Metric.sphere_subset_closedBall u.property) hx.1,
       by rw [inner_add_right, h_add, real_inner_self_eq_norm_sq, h_unitBall, hnorm, hx.2]; norm_num⟩
    have he := ((touchingCone_subset_normalCone _ _ hw) hux).2
    rw [inner_add_right, h_add, h_ball] at he
    have hle : ⟪w,x⟫ ≤ h K w := le_support K (innerSL ℝ w) hx.1
    have hge : ⟪w,u.val⟫ ≤ ‖w‖ := by simpa [hnorm] using real_inner_le_norm w u.val
    have hh : ⟪w,u.val⟫ = ‖w‖ * ‖u.val‖ := by rw [hnorm, mul_one]; linarith
    have hs := inner_eq_norm_mul_iff_real.mp hh
    rw [hnorm, one_smul] at hs
    exact Submodule.mem_span_singleton.mpr ⟨‖w‖, hs.symm⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
      (Submodule.subset_span (mem_touchingCone _ _))

/-- The subspace orthogonal to the touching cone of a ball summand has codimension one. -/
theorem finrank_perp_ball_add (K : Body n) (u : Sphere n) :
    Module.finrank ℝ (Submodule.span ℝ (touchingCone (ballBody n+K) u.val))ᗮ + 1 = n := by
  rw [span_touchingCone_ball_add]
  have hu : u.val ≠ 0 := fun he => by simpa [he] using mem_sphere_zero_iff_norm.mp u.property
  have hh := (ℝ ∙ u.val).finrank_add_finrank_orthogonal
  simpa [finrank_span_singleton hu, finrank_euclideanSpace, Nat.add_comm] using hh

theorem extremeDirections_cons_ball (C : Fin m → Body n) (hd : m+2 ≤ n) :
    extremeDirections (Fin.cons (ballBody n) C) = extremeDirections C := by
  classical
  let A : Fin (m+1) → Body n := Fin.cons (ballBody n) C
  have hs (I : Finset (Fin m)) : (∑ j ∈ I.map (Fin.succEmb _), A j) = ∑ j ∈ I, C j := by
    rw [Finset.sum_map]
    rfl
  ext u
  constructor
  · intro h I hI
    have hh := h (I.map (Fin.succEmb _)) hI.map
    change (I.map _).card ≤ Module.finrank ℝ (Submodule.span ℝ
      (touchingCone (∑ j ∈ I.map (Fin.succEmb _), A j) u.val))ᗮ at hh
    rw [hs I, Finset.card_map] at hh
    exact hh
  · intro h I hI
    by_cases hzero : (0 : Fin (m+1)) ∈ I
    · let K := ∑ j ∈ I.erase 0, A j
      have he : (∑ j ∈ I, A j) = ballBody n + K :=
        (Finset.add_sum_erase I A hzero).symm
      change I.card ≤ Module.finrank ℝ (Submodule.span ℝ (touchingCone (∑ j ∈ I, A j) u.val))ᗮ
      rw [he]
      have hdim := finrank_perp_ball_add K u
      have hcard := I.card_le_univ
      simp only [Fintype.card_fin] at hcard
      omega
    · let J := Finset.univ.filter (fun j : Fin m => j.succ ∈ I)
      have he : J.map (Fin.succEmb m) = I := by
        ext j
        refine Fin.cases ?_ (fun j => ?_) j
        · simp [J, hzero, Finset.mem_map]
        · simp [J, Finset.mem_map]
      rw [← he] at hI ⊢
      have hh := h J (Finset.map_nonempty.mp hI)
      change (J.map (Fin.succEmb m)).card ≤ Module.finrank ℝ (Submodule.span ℝ
        (touchingCone (∑ j ∈ J.map (Fin.succEmb _), A j) u.val))ᗮ
      rw [hs J, Finset.card_map]
      exact hh

end AFEquality
