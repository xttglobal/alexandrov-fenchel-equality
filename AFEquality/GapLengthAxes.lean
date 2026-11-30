/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthSource
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Orthonormal coordinates and the affine-line graphs used at
a gap. The positive transverse axis is oriented towards the far end. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric
open scoped RealInnerProductSpace

/-- For the axial ruling d and the oriented transverse ruling v, choose
a Euclidean frame taking the s-axis to d and putting v strictly on
the positive x-side of the initial plane. -/
theorem exists_ruling_page_axes (d v : Sphere 3)
    (distinct : v.val ∉ (ℝ ∙ d.val : Submodule ℝ (Space 3))) :
    ∃ R : Space 3 ≃ₗᵢ[ℝ] Space 3, R (xyz 1 0 0) = d.val ∧
      ∃ a b : ℝ, 0 < b ∧ R (xyz a b 0) = v.val := by
  let e := xyz 1 0 0
  let R := Submodule.reflection (ℝ ∙ (e-d.val))ᗮ
  have sends : R e = d.val := by
    apply Submodule.reflection_sub
    simp [e,xyz]
  let w := R.symm v.val
  let b := Real.sqrt ((w 1)^2+(w 2)^2)
  have bSq : b^2 = (w 1)^2+(w 2)^2 := Real.sq_sqrt (by positivity)
  have bp : 0 < b := by
    by_contra! nonpos
    have b0 : b = 0 := le_antisymm nonpos (Real.sqrt_nonneg _)
    have one : w 1=0 := by nlinarith [sq_nonneg (w 1),sq_nonneg (w 2)]
    have two : w 2=0 := by nlinarith [sq_nonneg (w 1),sq_nonneg (w 2)]
    have same : w=(w 0) • e := by
      ext j
      fin_cases j <;> simp [e,PiLp.smul_apply,one,two]
    apply distinct
    apply Submodule.mem_span_singleton.mpr
    refine ⟨w 0,?_⟩
    calc
      (w 0) • d.val = R ((w 0) • e) := by rw [map_smul,sends]
      _ = v.val := by rw [← same]; exact R.apply_symm_apply _
  let u := xyz (w 0) b 0
  have un : ‖u‖ = ‖w‖ := by
    have uq := EuclideanSpace.real_norm_sq_eq u
    have wq := EuclideanSpace.real_norm_sq_eq w
    simp [Fin.sum_univ_three,u] at uq wq
    nlinarith [norm_nonneg u,norm_nonneg w]
  let S := Submodule.reflection (ℝ ∙ (u-w))ᗮ
  have transverse : S u = w := Submodule.reflection_sub un
  have fixed : S e = e := by
    apply (Submodule.reflection_eq_self_iff _).mpr
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    simp [e,xyz,u,EuclideanSpace.inner_single_right,
      PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply]
  exact ⟨S.trans R,by change R (S e)=_; rw [fixed,sends],w 0,b,bp,by
    change R (S u)=_
    rw [transverse]
    exact R.apply_symm_apply _⟩

/-- The graph of a partner line obtained from an arbitrary direction
with nonzero x-coordinate. -/
def gapPartnerOfDirection (p d : Space 3) : GapPartnerLine :=
  ⟨p 0-p 1*(d 0/d 1),d 0/d 1,p 2-p 1*(d 2/d 1),d 2/d 1⟩

theorem gapPartnerOfDirection_point (p d : Space 3) (nz : d 1 ≠ 0) (x : ℝ) :
    (gapPartnerOfDirection p d).point x = p+((x-p 1)/d 1) • d := by
  ext j
  fin_cases j <;>
    simp [gapPartnerOfDirection,GapPartnerLine.point,GapPartnerLine.axis,
      GapPartnerLine.heightAt,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;>
    field_simp [nz] <;> ring

theorem gapPartnerOfDirection_range (p d : Space 3) (nz : d 1 ≠ 0) :
    range (gapPartnerOfDirection p d).point = range (fun t : ℝ => p+t • d) := by
  ext w
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,(gapPartnerOfDirection_point p d nz x).symm⟩
  · rintro ⟨t,rfl⟩
    refine ⟨p 1+t*d 1,?_⟩
    rw [gapPartnerOfDirection_point p d nz,add_sub_cancel_left,mul_div_cancel_right₀ _ nz]

/-- Rescaling or reversing the direction leaves the line graph unchanged. -/
theorem gapPartnerOfDirection_smul (p d : Space 3) {c : ℝ} (nz : c ≠ 0) :
    gapPartnerOfDirection p (c • d) = gapPartnerOfDirection p d := by
  simp [gapPartnerOfDirection,PiLp.smul_apply,smul_eq_mul,mul_div_mul_left _ _ nz]

/-- Express a short return in the positive x-coordinate of a page.
Both its x-coordinate and its shift along the s-axis are bounded by
the original arclength. This gives the numerical input to
`GapLengthLines.page_of_gap_incidence`. -/
theorem gap_return_in_page_coordinates {E : Set (Space 3)} (z : ℝ) (v : Sphere 3)
    (positive : 0 < v.val 1) {r ℓ : ℝ} (length : ℓ ≤ r/8)
    (returns : ∃ t ∈ Ioo 0 ℓ, xyz z 0 0+t • v.val ∈ E) :
    ∃ x ∈ Ioo 0 ℓ, (gapPartnerOfDirection (xyz z 0 0) v.val).point x ∈ E ∧
      |x*(gapPartnerOfDirection (xyz z 0 0) v.val).axisSlope| ≤ r/8 := by
  obtain ⟨t,ht,ext⟩ := returns
  have coord (j : Fin 3) : |v.val j| ≤ 1 := by
    simpa only [Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp v.property] using PiLp.norm_apply_le v.val j
  have bound (j : Fin 3) : t*|v.val j| ≤ t :=
    mul_le_of_le_one_right ht.1.le (coord j)
  refine ⟨t*v.val 1,⟨mul_pos ht.1 positive,?_⟩,?_,?_⟩
  · simpa [abs_of_pos positive] using (bound 1).trans_lt ht.2
  · simpa [gapPartnerOfDirection_point _ _ positive.ne',mul_div_cancel_right₀ _ positive.ne'] using ext
  · change |t*v.val 1*(v.val 0/v.val 1)| ≤ r/8
    have eq : t*v.val 1*(v.val 0/v.val 1) = t*v.val 0 := by field_simp
    rw [eq,abs_mul,abs_of_pos ht.1]
    exact (bound 0).trans (ht.2.le.trans length)

/-- The corresponding graph of the axial family over its first coordinate. -/
theorem gapAxialPoint_of_direction (D : Space 3 → Space 3) (p : Space 3)
    (nz : D p 0 ≠ 0) (s : ℝ) :
    gapAxialPoint (fun w => D w 1/D w 0) (fun w => D w 2/D w 0) p s =
      p+((s-p 0)/D p 0) • D p := by
  ext j
  fin_cases j <;>
    simp [gapAxialPoint,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;>
    field_simp [nz]
  all_goals ring

end AFEquality.Parabolic
