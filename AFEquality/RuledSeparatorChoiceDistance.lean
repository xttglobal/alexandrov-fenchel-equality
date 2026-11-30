/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledSeparatorChoiceCore

/-! The fixed first separator of the separator triple. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric

/-- The quotient of the two facet distances. The reciprocal of the distance
between the closed lower set and the compact upper set is a Lipschitz bound. -/
def quotientFacetSeparator {V : Type*} [MetricSpace V] {A B : Set V}
    (ac : IsClosed A) (bc : IsCompact B) (an : A.Nonempty) (bn : B.Nonempty) (ab : Disjoint A B) :
    FacetSeparator A B := by
  let a (p : V) := infDist p A
  let b (p : V) := infDist p B
  let h (p : V) := a p / (a p + b p)
  have minimum := bc.exists_isMinOn bn (continuous_infDist_pt (s := A)).continuousOn
  let z := minimum.choose
  have zb : z ∈ B := minimum.choose_spec.1
  have small := minimum.choose_spec.2
  let δ := a z
  have pos : 0<δ := (ac.notMem_iff_infDist_pos an).mp (fun za => disjoint_left.mp ab za zb)
  have bound (x : V) : δ ≤ a x + b x := by
    obtain ⟨y,yb,ey⟩ := bc.exists_infDist_eq_dist bn x
    have line : a y ≤ a x + dist y x := infDist_le_infDist_add_dist
    simpa only [b,ey,dist_comm y x] using (small yb).trans line
  have den (x : V) : 0<a x+b x := pos.trans_le (bound x)
  have range (x : V) : h x ∈ Icc (0:ℝ) 1 := ⟨div_nonneg infDist_nonneg (den x).le,
    (div_le_one (den x)).mpr (le_add_of_nonneg_right infDist_nonneg)⟩
  have cancel (x : V) : h x * (a x + b x) = a x := div_mul_cancel₀ _ (den x).ne'
  have step (x y : V) : h x-h y ≤ dist x y / δ := by
    have dl : a x-a y ≤ dist x y := by linarith only [show a x ≤ a y+dist x y from infDist_le_infDist_add_dist]
    have dr : b y-b x ≤ dist x y := by
      have near : b y ≤ b x+dist y x := infDist_le_infDist_add_dist
      rw [dist_comm y x] at near
      linarith
    apply le_trans _ (div_le_div_of_nonneg_left dist_nonneg pos (bound y))
    apply (le_div_iff₀ (den y)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left dl (sub_nonneg.mpr (range x).2),
      mul_le_mul_of_nonneg_left dr (range x).1,cancel x,cancel y]
  let K : NNReal := ⟨δ⁻¹,inv_nonneg.mpr pos.le⟩
  have lip : LipschitzWith K h := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,abs_le]
    have right := step x y
    have left := step y x
    rw [dist_comm y x] at left
    change -(δ⁻¹*dist x y) ≤ h x-h y ∧ h x-h y ≤ δ⁻¹*dist x y
    rw [← div_eq_inv_mul]
    exact ⟨by linarith,right⟩
  refine ⟨⟨h,lip.continuous⟩,⟨K,lip⟩,?_,?_,range⟩
  · intro x hx
    change a x / (a x+b x) = 0
    simp [a,infDist_zero_of_mem hx]
  · intro x hx
    have az : 0 < a x := (ac.notMem_iff_infDist_pos an).mp (fun ha => disjoint_left.mp ab ha hx)
    change a x / (a x+b x) = 1
    simp [b,infDist_zero_of_mem hx,az.ne']

@[simp] theorem quotientFacetSeparator_apply {V : Type*} [MetricSpace V] {A B : Set V}
    (ac : IsClosed A) (bc : IsCompact B) (an : A.Nonempty) (bn : B.Nonempty) (ab : Disjoint A B) (x : V) :
    (quotientFacetSeparator ac bc an bn ab).toFun x = infDist x A / (infDist x A + infDist x B) := rfl

end AFEquality.Parabolic
