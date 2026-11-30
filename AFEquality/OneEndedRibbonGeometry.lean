/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawContact
import Mathlib.Analysis.Normed.Operator.Banach

/-! Two contact triangles sharing an edge contain a relative disk in
the plane. Flat directions throughout each triangle are bounded by the
directions of the minimal contact face at its axial midpoint. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module

theorem small_plane_coordinates (d v : Space 3) (H : Submodule ℝ (Space 3))
    (eq : H=(ℝ ∙ d) ⊔ (ℝ ∙ v)) :
    ∃ δ>0, ∀ z ∈ H, ‖z‖<δ → ∃ s t : ℝ, |s|<1/4 ∧ |t|<1/4 ∧ s • d+t • v=z := by
  have hd : d ∈ H := eq ▸ (le_sup_left : (ℝ ∙ d) ≤ (ℝ ∙ d) ⊔ (ℝ ∙ v)) (Submodule.mem_span_singleton_self d)
  have hv : v ∈ H := eq ▸ (le_sup_right : (ℝ ∙ v) ≤ (ℝ ∙ d) ⊔ (ℝ ∙ v)) (Submodule.mem_span_singleton_self v)
  let L : (ℝ × ℝ) →L[ℝ] H := ((LinearMap.fst ℝ ℝ ℝ).smulRight (⟨d,hd⟩ : H) +
    (LinearMap.snd ℝ ℝ ℝ).smulRight (⟨v,hv⟩ : H)).toContinuousLinearMap
  have surj : Function.Surjective L := by
    intro z
    have mem : z.val ∈ (ℝ ∙ d) ⊔ (ℝ ∙ v) := by rw [← eq]; exact z.property
    obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp mem
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hb
    exact ⟨(s,t),Subtype.ext (by change s • d+t • v=z.val; rw [hs,ht,e])⟩
  let U := {z : ℝ × ℝ | |z.1|<1/4 ∧ |z.2|<1/4}
  have op : IsOpen U := (isOpen_lt continuous_fst.abs continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const)
  have at0 : (0 : H) ∈ L '' U := ⟨0,by norm_num [U],map_zero _⟩
  obtain ⟨δ,pos,inc⟩ := Metric.isOpen_iff.mp (L.isOpenMap surj U op) _ at0
  refine ⟨δ,pos,?_⟩
  intro z hz small
  obtain ⟨⟨s,t⟩,bound,h⟩ := inc (mem_ball_zero_iff.mpr (show ‖(⟨z,hz⟩ : H)‖<δ from small))
  exact ⟨s,t,bound.1,bound.2,congrArg Subtype.val h⟩

theorem triangle_flat_directions {Ω : Set (Space 3)} {f : Space 3 → ℝ}
    (hf : ConvexOn ℝ Ω f) (p : Space 3 →L[ℝ] ℝ) (x d v : Space 3) (H : Submodule ℝ (Space 3))
    (hd : d ∈ H) (hv : v ∈ H) (pos : x+v ∈ contactSet Ω f p) (neg : x-v ∈ contactSet Ω f p)
    (tip : x+2 • d ∈ contactSet Ω f p) (mid : x+d ∈ contactSet Ω f p)
    (rank : gapFlatSpace Ω f (x+d)=H) (s t : ℝ) (hs : 0 ≤ s) (boundS : |s|<1/4) (boundT : |t|<1/4) :
    gapFlatSpace Ω f (x+s • d+t • v) ≤ H := by
  let C := contactSet Ω f p
  have cv : Convex ℝ C := convex_contactSet hf p
  let w : Fin 3 → ℝ := ![s/2,(1-s/2+t)/2,(1-s/2-t)/2]
  let z : Fin 3 → Space 3 := ![x+2 • d,x+v,x-v]
  have positive (k : Fin 3) : 0 ≤ w k := by
    obtain ⟨sl,su⟩ := abs_lt.mp boundS
    obtain ⟨tl,tu⟩ := abs_lt.mp boundT
    fin_cases k <;> simp [w] <;> linarith
  have one : ∑ k, w k=1 := by simp [w,Fin.sum_univ_three]; ring
  have inside (k : Fin 3) : z k ∈ C := by fin_cases k <;> first | exact tip | exact pos | exact neg
  have total := cv.sum_mem (fun k _ => positive k) one (fun k _ => inside k)
  have eq : ∑ k, w k • z k = x+s • d+t • v := by simp [w,z,Fin.sum_univ_three]; module
  rw [eq] at total
  have hm : lineGerms C cv (x+d) mid=H := by
    simpa only [gapFlatSpace,flatDirectionsOn_eq_lineGerms hf mid.1 mid.2,Submodule.span_eq] using rank
  have dir : x+s • d+t • v-(x+d) ∈ H := by
    rw [show x+s • d+t • v-(x+d)=(s-1) • d+t • v by module]
    exact H.add_mem (H.smul_mem _ hd) (H.smul_mem _ hv)
  have below := lineGerms_le_of_mem_flatFace cv mid (show x+s • d+t • v ∈ flatFace C cv (x+d) mid from ⟨total,hm.symm ▸ dir⟩)
  rw [gapFlatSpace,flatDirectionsOn_eq_lineGerms hf total.1 total.2,Submodule.span_eq,← hm]
  exact below

end AFEquality.Parabolic
