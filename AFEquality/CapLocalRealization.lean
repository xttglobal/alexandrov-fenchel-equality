/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CapAreaComparison
import AFEquality.LocalMixedMeasure

/-! A translated ball can be joined to two local realizations so they
keep both original support functions on an inner cap and agree everywhere
outside an outer cap. Both resulting bodies have nonempty interior. -/

noncomputable section
namespace AFEquality
open Set Metric MeasureTheory
open scoped RealInnerProductSpace

private theorem closedBall_support {n : ℕ} (z : Space n) {r : ℝ} (hr : 0 < r) :
    ∃ B : Body n, (interior (B : Set (Space n))).Nonempty ∧
      ∀ w : Sphere n, sphereSupport B w = ⟪w.val,z⟫+r := by
  let B : Body n := ⟨closedBall z r,convex_closedBall _ _,isCompact_closedBall _ _,⟨z,mem_closedBall_self hr.le⟩⟩
  refine ⟨B,⟨z,interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self hr)⟩,?_⟩
  intro w
  have unit := mem_sphere_zero_iff_norm.mp w.property
  apply le_antisymm
  · apply (support_le B (innerSL ℝ w.val)).mpr
    intro y hy
    have bound := real_inner_le_norm w.val (y-z)
    rw [inner_sub_right,unit,one_mul] at bound
    change ⟪w.val,y⟫ ≤ ⟪w.val,z⟫+r
    linarith [show ‖y-z‖ ≤ r from mem_closedBall_iff_norm.mp hy]
  · have mem : z+r • w.val ∈ B := by
      change z+r • w.val ∈ closedBall z r
      rw [mem_closedBall_iff_norm,add_sub_cancel_left,norm_smul,unit,mul_one,Real.norm_of_nonneg hr.le]
    have lower := le_support B (innerSL ℝ w.val) mem
    change ⟪w.val,z+r • w.val⟫ ≤ sphereSupport B w at lower
    simpa [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,unit] using lower

/-- A simultaneous mask for two convex bodies. Near the pole
each support function is preserved exactly. Normals in the exterior see
only the common ball. -/
theorem mask_caps {n : ℕ} (K P : Body n) (u : Sphere n) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ∃ B : Body n, (interior (B : Set (Space n))).Nonempty ∧
      (∀ w : Sphere n, b ≤ ⟪w.val,u.val⟫ →
        sphereSupport (hullPair K B) w=sphereSupport K w ∧ sphereSupport (hullPair P B) w=sphereSupport P w) ∧
      (∀ w : Sphere n, ⟪w.val,u.val⟫ ≤ a →
        sphereSupport (hullPair K B) w=sphereSupport B w ∧ sphereSupport (hullPair P B) w=sphereSupport B w) := by
  let M := max ‖sphereSupport K‖ ‖sphereSupport P‖
  let s := (2*(M+1))/(b-a)
  have M₀ : 0 ≤ M := (norm_nonneg _).trans (le_max_left _ _)
  have sp : 0 < s := div_pos (by positivity) (sub_pos.mpr hab)
  have scale : s*(b-a)=2*(M+1) := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
  let r := s*((a+b)/2)
  have rp : 0 < r := mul_pos sp (by linarith)
  obtain ⟨B,full,ball⟩ := closedBall_support ((-s) • u.val) rp
  have val (w : Sphere n) : sphereSupport B w= r-s*⟪w.val,u.val⟫ := by rw [ball,real_inner_smul_right]; ring
  have h (L : Body n) (le : ‖sphereSupport L‖ ≤ M) (w : Sphere n) : |sphereSupport L w| ≤ M :=
    ((sphereSupport L).norm_coe_le_norm w).trans le
  have lk (w) := abs_le.mp (h K (le_max_left _ _) w)
  have lp (w) := abs_le.mp (h P (le_max_right _ _) w)
  refine ⟨B,full,?_,?_⟩
  · intro w hw
    have weak : sphereSupport B w ≤ -M := by
      rw [val]; dsimp [r]; nlinarith only [scale,mul_le_mul_of_nonneg_left hw sp.le]
    exact ⟨(h_hullPair K B w.val).trans (max_eq_left (weak.trans (lk w).1)),
      (h_hullPair P B w.val).trans (max_eq_left (weak.trans (lp w).1))⟩
  · intro w hw
    have weak : M ≤ sphereSupport B w := by
      rw [val]; dsimp [r]; nlinarith only [scale,mul_le_mul_of_nonneg_left hw sp.le]
    exact ⟨(h_hullPair K B w.val).trans (max_eq_right ((lk w).2.trans weak)),
      (h_hullPair P B w.val).trans (max_eq_right ((lp w).2.trans weak))⟩

end AFEquality
