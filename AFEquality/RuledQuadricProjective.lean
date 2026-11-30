/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ParabolicTilt

/-! Positive projective charts for the ruled-quadric normal form.
The last homogeneous coordinate supplies both the chart domain and the weight
in the perspective transform of a convex function. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Set Metric
open scoped Topology

abbrev Homogeneous := Space 3 × ℝ
abbrev Transformation := Homogeneous ≃ₗ[ℝ] Homogeneous

def weight (M : Transformation) (x : Space 3) := (M (x,1)).2
def chart (M : Transformation) (x : Space 3) := (weight M x)⁻¹ • (M (x,1)).1
def domain (M : Transformation) := {x | 0 < weight M x}
def perspective (M : Transformation) (f : Space 3 → ℝ) (x : Space 3) := weight M x * f (chart M x)

theorem continuous_weight (M : Transformation) : Continuous (weight M) :=
  continuous_snd.comp (M.toLinearMap.continuous_of_finiteDimensional.comp (continuous_id.prodMk continuous_const))

theorem open_domain (M : Transformation) : IsOpen (domain M) :=
  isOpen_lt continuous_const (continuous_weight M)

theorem chart_homogeneous (M : Transformation) {x : Space 3} (hx : weight M x ≠ 0) :
    (chart M x,1) = (weight M x)⁻¹ • M (x,1) := by
  apply Prod.ext
  · rfl
  · change 1 = (weight M x)⁻¹ * weight M x
    rw [inv_mul_cancel₀ hx]

theorem inverse_homogeneous (M : Transformation) {x : Space 3} (hx : weight M x ≠ 0) :
    M.symm (chart M x,1) = (weight M x)⁻¹ • (x,1) := by
  rw [chart_homogeneous M hx,map_smul,M.symm_apply_apply]

theorem weight_inverse (M : Transformation) {x : Space 3} (hx : weight M x ≠ 0) :
    weight M.symm (chart M x) = (weight M x)⁻¹ := by
  rw [weight,inverse_homogeneous M hx]
  simp

theorem chart_inverse (M : Transformation) {x : Space 3} (hx : weight M x ≠ 0) :
    chart M.symm (chart M x) = x := by
  rw [chart,weight_inverse M hx,inverse_homogeneous M hx]
  change ((weight M x)⁻¹)⁻¹ • ((weight M x)⁻¹ • x) = x
  rw [inv_inv,smul_smul,mul_inv_cancel₀ hx,one_smul]

theorem continuousOn_chart (M : Transformation) : ContinuousOn (chart M) (domain M) :=
  ((continuous_weight M).continuousOn.inv₀ fun _ hx => ne_of_gt hx).smul
    (continuous_fst.comp (M.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_id.prodMk continuous_const))).continuousOn

/-- The positive chart and its inverse are a homeomorphism between open half-spaces. -/
def chartHomeomorph (M : Transformation) : domain M ≃ₜ domain M.symm where
  toFun x := ⟨chart M x,by change 0 < weight M.symm _; rw [weight_inverse M (ne_of_gt x.property)]; exact inv_pos.mpr x.property⟩
  invFun x := ⟨chart M.symm x,by change 0 < weight M.symm.symm _; rw [weight_inverse M.symm (ne_of_gt x.property)]; exact inv_pos.mpr x.property⟩
  left_inv x := Subtype.ext (chart_inverse M (ne_of_gt x.property))
  right_inv x := Subtype.ext (chart_inverse M.symm (ne_of_gt x.property))
  continuous_toFun := (continuousOn_iff_continuous_restrict.mp (continuousOn_chart M)).subtype_mk _
  continuous_invFun := (continuousOn_iff_continuous_restrict.mp (continuousOn_chart M.symm)).subtype_mk _

private theorem map_combination (M : Transformation) (x y : Space 3) {a b : ℝ} (sum : a+b=1) :
    M (a • x + b • y,1) = a • M (x,1) + b • M (y,1) := by
  rw [← map_smul,← map_smul,← map_add]
  exact congrArg M (Prod.ext rfl (by simpa using sum.symm))

theorem weight_combination (M : Transformation) (x y : Space 3) {a b : ℝ} (sum : a+b=1) :
    weight M (a • x + b • y) = a * weight M x + b * weight M y :=
  congrArg Prod.snd (map_combination M x y sum)

theorem convex_domain (M : Transformation) : Convex ℝ (domain M) := by
  intro x hx y hy a b ha hb sum
  change 0 < weight M (a • x + b • y)
  rw [weight_combination M _ _ sum]
  rcases ha.eq_or_lt with rfl | hp
  · simpa [show b = 1 by simpa using sum] using (show 0 < weight M y from hy)
  · exact add_pos_of_pos_of_nonneg (mul_pos hp hx) (mul_nonneg hb (le_of_lt hy))

theorem weighted_chart (M : Transformation) {x : Space 3} (hx : x ∈ domain M) :
    weight M x • chart M x = (M (x,1)).1 := by
  rw [chart,smul_smul,mul_inv_cancel₀ (ne_of_gt hx),one_smul]

theorem chart_combination (M : Transformation) {x y : Space 3} (hx : x ∈ domain M) (hy : y ∈ domain M)
    {a b : ℝ} (sum : a+b=1) :
    chart M (a • x+b • y) =
      (a * weight M x / weight M (a • x+b • y)) • chart M x +
      (b * weight M y / weight M (a • x+b • y)) • chart M y := by
  conv_lhs => rw [chart,map_combination M x y sum]
  change _ • (a • (M (x,1)).1 + b • (M (y,1)).1) = _
  rw [← weighted_chart M hx,← weighted_chart M hy,smul_add]
  simp only [smul_smul,div_eq_inv_mul]

/-- Perspective preserves convexity in an open projective chart. -/
theorem convexOn_perspective (M : Transformation) {V Ω : Set (Space 3)} (cv : Convex ℝ V)
    (pos : V ⊆ domain M) (into : MapsTo (chart M) V Ω) {f : Space 3 → ℝ} (hf : ConvexOn ℝ Ω f) :
    ConvexOn ℝ V (perspective M f) := by
  refine ⟨cv,?_⟩
  intro x hx y hy a b ha hb sum
  let z := a • x + b • y
  have wz : 0 < weight M z := pos (cv hx hy ha hb sum)
  let c := a * weight M x / weight M z
  let d := b * weight M y / weight M z
  have cp : 0 ≤ c := div_nonneg (mul_nonneg ha (le_of_lt (pos hx))) wz.le
  have dp : 0 ≤ d := div_nonneg (mul_nonneg hb (le_of_lt (pos hy))) wz.le
  have cd : c+d=1 := by rw [← add_div,← weight_combination M x y sum,div_self wz.ne']
  have convex := hf.2 (into hx) (into hy) cp dp cd
  have cz : chart M z = c • chart M x + d • chart M y := chart_combination M (pos hx) (pos hy) sum
  rw [← cz] at convex
  change weight M z * f (chart M z) ≤ a * (weight M x * f (chart M x)) + b * (weight M y * f (chart M y))
  apply (mul_le_mul_of_nonneg_left convex wz.le).trans_eq
  change weight M z * (c * _ + d * _) = _
  dsimp only [c,d]
  field_simp [wz.ne']

theorem perspective_inverse (M : Transformation) (f : Space 3 → ℝ) {x : Space 3} (hx : x ∈ domain M) :
    perspective M (perspective M.symm f) x = f x := by
  rw [perspective,perspective,weight_inverse M (ne_of_gt hx),chart_inverse M (ne_of_gt hx),
    ← mul_assoc,mul_inv_cancel₀ (ne_of_gt hx),one_mul]

end AFEquality.RuledQuadric
