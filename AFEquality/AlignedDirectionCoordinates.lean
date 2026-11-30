/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.AlignedChordSweep
import AFEquality.DenseFlatProbes

/-! A uniform two-sided contact segment near a rank-one flat must cross a
fixed pair of parallel lines in the plane. Its rescaled slope is bounded. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module

theorem flat_coordinate_normal (T : Submodule ℝ (Space 3)) {v : Space 3} (outside : v ∉ T) :
    ∃ q : Space 3 →L[ℝ] ℝ, (∀ d ∈ T, q d=0) ∧ q v=1 := by
  have e := mt ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff T v).mp) outside
  push_neg at e
  obtain ⟨l,lh,ne⟩ := e
  let q : Space 3 →L[ℝ] ℝ := (l v)⁻¹ • l.toContinuousLinearMap
  have h := (T.mem_dualAnnihilator l).mp lh
  exact ⟨q,fun d hd => by change (l v)⁻¹*l d=0; rw [h d hd,mul_zero],
    by change (l v)⁻¹*l v=1; exact inv_mul_cancel₀ ne⟩

theorem midpoint_scale {f : Space 3 → ℝ} (hf : ConvexOn ℝ univ f) {y w : Space 3}
    (mid : f (y+w)+f (y-w)=2*f y) {t : ℝ} (bound : |t|≤1) :
    f (y+t • w)+f (y-t • w)=2*f y := by
  let C := {d : Space 3 | f (y+d)+f (y-d)=2*f y}
  have cv : Convex ℝ C := convex_midpoint_offsets hf y
  have neg : -w ∈ C := by simpa [C,sub_eq_add_neg,add_comm] using mid
  obtain ⟨lo,hi⟩ := abs_le.mp bound
  have inc := cv (show w ∈ C from mid) neg (by linarith : 0≤(1+t)/2) (by linarith : 0≤(1-t)/2) (by ring)
  have eq : ((1+t)/2) • w+((1-t)/2) • (-w)=t • w := by module
  rwa [eq] at inc

theorem near_rank_one_transverse {f : Space 3 → ℝ} (cont : Continuous f) (x : Space 3) (v : Sphere 3)
    (line : symmetricFlatDirections f x ⊆ (ℝ ∙ v.val : Submodule ℝ (Space 3)))
    (q : Space 3 →L[ℝ] ℝ) (unit : q v.val=1) {r : ℝ} (hr : 0<r) :
    ∃ δ>0, ∀ y ∈ ball x δ, ∀ w : Space 3, ‖w‖=r →
      f (y+w)+f (y-w)=2*f y → r/2 < |q w| := by
  let W := sphere (0 : Space 3) r
  letI : CompactSpace W := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let bad := {z : Space 3 × W | f (z.1+z.2.val)+f (z.1-z.2.val)=2*f z.1 ∧ |q z.2.val|≤r/2}
  have closed : IsClosed bad := by
    change IsClosed ({z : Space 3 × W | f (z.1+z.2.val)+f (z.1-z.2.val)=2*f z.1} ∩ _)
    apply IsClosed.inter
    · apply isClosed_eq <;> fun_prop
    · exact isClosed_le (f := fun z : Space 3 × W => |q z.2.val|) (by fun_prop)
        (continuous_const : Continuous (fun _ : Space 3 × W => r/2))
  have miss : x ∈ (Prod.fst '' bad)ᶜ := by
    rintro ⟨⟨z,w⟩,⟨mid,small⟩,eq⟩
    change z=x at eq
    subst z
    have flat := line (show w.val ∈ symmetricFlatDirections f x from ⟨1,zero_lt_one,by simpa using mid⟩)
    obtain ⟨t,eq⟩ := Submodule.mem_span_singleton.mp flat
    have size : ‖w.val‖=r := mem_sphere_zero_iff_norm.mp w.property
    rw [← eq,norm_smul,mem_sphere_zero_iff_norm.mp v.property,mul_one,Real.norm_eq_abs] at size
    change |q w.val|≤r/2 at small
    rw [← eq,map_smul,smul_eq_mul,unit,mul_one,size] at small
    linarith
  obtain ⟨δ,pos,avoid⟩ := Metric.isOpen_iff.mp (isClosedMap_fst_of_compactSpace _ closed).isOpen_compl x miss
  refine ⟨δ,pos,?_⟩
  intro y hy w norm mid
  by_contra! small
  exact avoid hy ⟨(y,⟨w,mem_sphere_zero_iff_norm.mpr norm⟩),⟨mid,small⟩,rfl⟩

end AFEquality.Parabolic
