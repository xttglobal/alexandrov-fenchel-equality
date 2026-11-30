/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SummedFlats
import AFEquality.OpenCellSlopes

/-! Full dimension of a contact flat is equivalent to the point lying inside
an affine cell. This handles the open-cell exception in the separator-value
argument. -/

noncomputable section
namespace AFEquality
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem lineGerms_eq_top_iff {C : Set E} (hc : Convex ℝ C) {x : E} (hx : x ∈ C) :
    lineGerms C hc x hx = ⊤ ↔ x ∈ interior C := by
  constructor
  · intro top
    have endp (d : E) : ∃ s : ℝ, 0 < s ∧ x+s • d ∈ C := by
      have mem : d ∈ lineGerms C hc x hx := top ▸ Submodule.mem_top
      obtain ⟨t,ht,hp,_⟩ := (mem_lineGerms_iff C hc x hx d).mp mem
      exact ⟨t,ht,hp⟩
    let A := affineSpan ℝ C
    have xA : x ∈ A := subset_affineSpan ℝ C hx
    have span : affineSpan ℝ C = ⊤ := by
      apply top_unique
      intro y _
      obtain ⟨s,hs,mem⟩ := endp (y-x)
      have zA := A.smul_vsub_vadd_mem s⁻¹ (subset_affineSpan ℝ C mem) xA xA
      change s⁻¹ • (x+s • (y-x)-x)+x ∈ A at zA
      simpa only [add_sub_cancel_left,← mul_smul,inv_mul_cancel₀ hs.ne',one_smul,sub_add_cancel] using zA
    obtain ⟨y,hy⟩ := hc.interior_nonempty_iff_affineSpan_eq_top.mpr span
    obtain ⟨s,hs,hz⟩ := endp (x-y)
    let z := x+s • (x-y)
    have line : z-y = (1+s) • (x-y) := by dsimp [z]; module
    have hsum : 1 < 1+s := by linarith
    have t : (1+s)⁻¹ ∈ Ioo (0:ℝ) 1 := ⟨inv_pos.mpr (by linarith),inv_lt_one_of_one_lt₀ hsum⟩
    have h := hc.openSegment_interior_self_subset_interior hy hz (lineMap_mem_openSegment ℝ y z t)
    rwa [AffineMap.lineMap_apply_module',line,← mul_smul,inv_mul_cancel₀ (by linarith : 1+s ≠ 0),
      one_smul,sub_add_cancel] at h
  · intro h
    apply top_unique
    intro d _
    have c : Continuous (fun t : ℝ => x+t • d) := by fun_prop
    exact (c.tendsto 0) (by simpa using mem_interior_iff_mem_nhds.mp h)

/-- A full-dimensional flat forces any chosen subgradient at the point to be
the slope of an open affine cell. -/
theorem subgrad_mem_openCellSlopes_of_full_flat {Ω : Set E} {φ : E → ℝ} (hf : ConvexOn ℝ Ω φ)
    {x : E} (hx : x ∈ Ω) {p : E →L[ℝ] ℝ} (hp : p ∈ subgradOn Ω φ x)
    (full : Module.finrank ℝ (Submodule.span ℝ (flatDirectionsOn Ω φ x)) = Module.finrank ℝ E) :
    p ∈ Separator.openCellSlopes Ω φ := by
  let C := Parabolic.contactSet Ω φ p
  have xc : x ∈ C := ⟨hx,hp⟩
  let V := lineGerms C (Parabolic.convex_contactSet hf p) x xc
  have e : flatDirectionsOn Ω φ x = (V : Set E) := flatDirectionsOn_eq_lineGerms hf hx hp
  rw [e,Submodule.span_eq] at full
  have top : V = ⊤ := Submodule.eq_top_of_finrank_eq full
  have hi := (lineGerms_eq_top_iff (Parabolic.convex_contactSet hf p) xc).mp top
  refine ⟨interior C,φ x-p x,isOpen_interior,⟨x,hi⟩,fun z hz => (show z ∈ C from interior_subset hz).1,?_⟩
  intro z hz
  have e := Parabolic.contact_intercept (show z ∈ Parabolic.contactSet Ω φ p from interior_subset hz) xc
  linarith

end AFEquality
