/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledSegmentWidth
import AFEquality.RaySupport

/-! A low boundary point near the parabolic box. In a planar
wall choose the descending direction whose first coordinate is zero.
Height is exactly linear along this direction. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter Module
open scoped Topology

private theorem planar_unit_at_fixed_first (V : Submodule ℝ (Space 3)) (dim : finrank ℝ V=2) :
    ∃ v ∈ V, ‖v‖=1 ∧ v 0=0 := by
  let e : V →ₗ[ℝ] ℝ := (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 3)).domRestrict V
  have rank := e.finrank_range_add_finrank_ker
  have bound := e.range.finrank_le
  rw [finrank_self] at bound
  have ne : e.ker ≠ ⊥ := by intro eq; rw [eq,finrank_bot,dim] at rank; omega
  obtain ⟨w,hw,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have wne : (w.val : Space 3) ≠ 0 := fun h => nz (Subtype.ext h)
  refine ⟨‖w.val‖⁻¹ • w.val,V.smul_mem _ w.2,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr wne)]
  · change ‖w.val‖⁻¹ * w.val 0=0
    rw [show w.val 0=0 from LinearMap.mem_ker.mp hw,mul_zero]

private theorem ray_exits_at_intrinsic_frontier {C : Set (Space 3)} (closed : IsClosed C)
    {x v : Space 3} (hx : x ∈ C) (dir : v ∈ (affineSpan ℝ C).direction) {r : ℝ} (hr : 0 < r)
    (out : x+r • v ∉ C) : ∃ t ∈ Icc (0:ℝ) r, x+t • v ∈ intrinsicFrontier ℝ C := by
  let S := affineSpan ℝ C
  let l (t : ℝ) : S := ⟨x+t • v,by
    simpa only [vadd_eq_add,add_comm] using AffineSubspace.vadd_mem_of_mem_direction
      (S.direction.smul_mem t dir) (subset_affineSpan ℝ C hx)⟩
  have cont : Continuous (fun t : ℝ => x+t • v) := by fun_prop
  have cont' : Continuous l := cont.subtype_mk _
  let A := Icc 0 r ∩ (fun t : ℝ => x+t • v) ⁻¹' C
  have comp : IsCompact A := isCompact_Icc.inter_right (closed.preimage cont)
  have zero : 0 ∈ A := ⟨⟨le_rfl,hr.le⟩,by simpa using hx⟩
  obtain ⟨t,ht,top⟩ := comp.exists_isMaxOn ⟨0,zero⟩ continuous_id.continuousOn
  have small : t < r := ht.1.2.lt_of_ne (fun eq => out (eq ▸ ht.2))
  refine ⟨t,ht.1,mem_intrinsicFrontier.mpr ⟨l t,⟨subset_closure ht.2,?_⟩,rfl⟩⟩
  intro inside
  have near := (cont'.tendsto t) (isOpen_interior.mem_nhds inside)
  obtain ⟨s,gt,lt,ent⟩ := (Filter.Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ s : ℝ in 𝓝[>] t, t < s)
    ((Filter.Eventually.and (gt_mem_nhds small) near).filter_mono nhdsWithin_le_nhds)).exists
  have ent' : l s ∈ (Subtype.val ⁻¹' C : Set S) := interior_subset ent
  exact gt.not_ge (top ⟨⟨ht.1.1.trans gt.le,lt.le⟩,ent'⟩)

theorem signed_low_wall_boundary {C Ω N : Set (Space 3)} (closed : IsClosed C)
    (dim : finrank ℝ (affineSpan ℝ C).direction=2)
    {f : Space 3 → ℝ} (fc : ConvexOn ℝ Ω f) (inc : N ⊆ Ω)
    (aff : affineOnDoubleRulings N f) (flat : doubleRulingFlats N f)
    {x : Space 3} (member : x ∈ C) {r L : ℝ} (hr : 0 < r) (hL : L ≤ 1)
    (scale : r ≤ L/250) (box : x ∈ parabolicBox r) {P : Space 3 →L[ℝ] ℝ}
    (σ : ℝ) (sign : |σ|=1)
    (wall : ∀ y ∈ C, dist y x ≤ r → y ∈ contactSet Ω f P ∧ 0 ≤ σ*height y)
    (patch : ∀ t ∈ Icc (-L) L, ∀ s ∈ Icc (-L) L, gridPoint s t ∈ N) :
    ∃ y ∈ intrinsicFrontier ℝ C, dist y x ≤ r ∧ 0 ≤ σ*height y ∧ σ*height y ≤ 3*r^2 := by
  let V := (affineSpan ℝ C).direction
  obtain ⟨w,hw,wu,w0⟩ := planar_unit_at_fixed_first V dim
  have choose : ∃ v ∈ V, ‖v‖=1 ∧ v 0=0 ∧ σ*(v 2-x 0*v 1) ≤ 0 := by
    by_cases h : σ*(w 2-x 0*w 1) ≤ 0
    · exact ⟨w,hw,wu,w0,h⟩
    · refine ⟨-w,V.neg_mem hw,by rwa [norm_neg],by change -w 0=0; simp [w0],?_⟩
      change σ*(-w 2-x 0*(-w 1)) ≤ 0
      linarith only [h]
  obtain ⟨v,hv,unit,v0,neg⟩ := choose
  let a := σ*(v 2-x 0*v 1)
  have height' (t : ℝ) : σ*height (x+t • v)=σ*height x+t*a := by
    simp [height,a,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,v0]; ring
  have dist' (t : ℝ) (ht : 0 ≤ t) : dist (x+t • v) x=t := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,unit,mul_one,Real.norm_of_nonneg ht]
  have bounds := wall x member (by simpa using hr.le)
  have heightBound := abs_height_on_box box
  have absH (y : Space 3) : |σ*height y|=|height y| := by rw [abs_mul,sign,one_mul]
  have H : σ*height x ≤ 3*r^2 := (le_abs_self _).trans ((absH x).le.trans heightBound)
  have Lpos : 0 < L := by linarith
  have vr (j : Fin 3) : |v j| ≤ 1 := by simpa only [unit,Real.norm_eq_abs] using PiLp.norm_apply_le v j
  have out : x+r • v ∉ C := by
    intro yr
    obtain ⟨atY,positive⟩ := wall _ yr (dist' r hr.le).le
    have hY : |height (x+r • v)| ≤ 3*r^2 := by rw [← absH,abs_of_nonneg positive,height']; linarith only [H,mul_nonpos_of_nonneg_of_nonpos hr.le neg]
    have y0 : (x+r • v) 0=x 0 := by simp [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,v0]
    have y1 : |(x+r • v) 1| ≤ 2*r := by
      change |x 1+r*v 1| ≤ 2*r
      have h := mul_le_mul_of_nonneg_left (vr 1) hr.le
      rw [← abs_of_pos hr,← abs_mul] at h
      linarith only [h,box.2.1,abs_add_le (x 1) (r*v 1),abs_of_pos hr]
    have xt := abs_le.mp box.2.1
    have yt := abs_le.mp y1
    have s0 : |x 0| ≤ L/2 := box.1.trans (by linarith)
    have bound := double_contact_segment_width fc inc aff flat bounds.1 atY Lpos s0 (y0 ▸ s0) heightBound hY
      (fun t ht => patch t (uIcc_subset_Icc ⟨by linarith only [xt.1,scale,Lpos],by linarith only [xt.2,scale,Lpos]⟩
        ⟨by linarith only [yt.1,scale,Lpos],by linarith only [yt.2,scale,Lpos]⟩ ht))
    rw [show (x+r • v) 1-x 1=r*v 1 by change x 1+r*v 1-x 1=_; ring,
      abs_mul,abs_of_pos hr,le_div_iff₀ Lpos] at bound
    have small : |v 1| ≤ 1/2 := by
      have b : |v 1| * L ≤ 96*r := le_of_mul_le_mul_left (a := r) (by nlinarith only [bound]) hr
      exact le_of_mul_le_mul_right (a := L) (by linarith only [b,scale,Lpos]) Lpos
    have slope : -a ≤ 3*r := le_of_mul_le_mul_left (a := r) (by rw [height'] at positive; nlinarith only [positive,H]) hr
    have prod := mul_le_mul box.1 (vr 1) (abs_nonneg _) hr.le
    rw [← abs_mul,mul_one] at prod
    have ab : |v 2-x 0*v 1| ≤ 3*r := by
      have aBound : |a| ≤ 3*r := by rwa [abs_of_nonpos neg]
      rwa [show |a|=|v 2-x 0*v 1| by dsimp only [a]; rw [abs_mul,sign,one_mul]] at aBound
    have v2 : |v 2| ≤ 4*r := by
      have tri := abs_add_le (v 2-x 0*v 1) (x 0*v 1)
      rw [sub_add_cancel] at tri
      linarith only [ab,prod,tri]
    have bound₂ : |v 2| ≤ 1/2 := v2.trans (by linarith)
    have norm := EuclideanSpace.real_norm_sq_eq v
    rw [Fin.sum_univ_three,unit,v0] at norm
    have sqb {z : ℝ} (h : |z| ≤ 1/2) : z^2 ≤ (1/2 : ℝ)^2 := by simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg z) (by norm_num : (0:ℝ) ≤ 1/2)).mpr h
    nlinarith only [norm,sqb small,sqb bound₂]
  obtain ⟨t,ht,front⟩ := ray_exits_at_intrinsic_frontier closed member hv hr out
  have d := (dist' t ht.1).le.trans ht.2
  refine ⟨_,front,d,(wall _ (intrinsicFrontier_subset closed front) d).2,?_⟩
  rw [height']
  linarith only [H,mul_nonpos_of_nonneg_of_nonpos ht.1 neg]

theorem low_wall_boundary {C Ω N : Set (Space 3)} (closed : IsClosed C)
    (dim : finrank ℝ (affineSpan ℝ C).direction=2)
    {f : Space 3 → ℝ} (fc : ConvexOn ℝ Ω f) (inc : N ⊆ Ω)
    (aff : affineOnDoubleRulings N f) (flat : doubleRulingFlats N f)
    {x : Space 3} (member : x ∈ C) {r L : ℝ} (hr : 0 < r) (hL : L ≤ 1)
    (scale : r ≤ L/250) (box : x ∈ parabolicBox r) {P : Space 3 →L[ℝ] ℝ}
    (wall : ∀ y ∈ C, dist y x ≤ r → y ∈ contactSet Ω f P ∧ 0 ≤ height y)
    (patch : ∀ t ∈ Icc (-L) L, ∀ s ∈ Icc (-L) L, gridPoint s t ∈ N) :
    ∃ y ∈ intrinsicFrontier ℝ C, dist y x ≤ r ∧ 0 ≤ height y ∧ height y ≤ 3*r^2 := by
  simpa only [one_mul] using signed_low_wall_boundary closed dim fc inc aff flat member hr hL scale box 1
    (by norm_num) (fun y hy dst => ⟨(wall y hy dst).1,by simpa using (wall y hy dst).2⟩) patch

end AFEquality.Parabolic
