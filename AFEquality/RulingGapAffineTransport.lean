/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapExclusion
import AFEquality.RulingGapFacets

/-! How the positive and negative parts of the chart's original flat
hypothesis supply the complete ruling-contact geometry on the ball. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter
open scoped Topology

private theorem grid_affine_move (c t s : ℝ) :
    gridPoint c t+(s-c) • ruling t=gridPoint s t := by
  ext j
  fin_cases j <;> simp [gridPoint,ruling,PiLp.add_apply,PiLp.smul_apply] <;> ring

/-- Flatness of the ruling directions makes the entry affine along the
entire portion of every ruling in the convex neighborhood. -/
theorem affineOnDoubleRulings_of_flatDirections {Ω N : Set (Space 3)} {F : Space 3 → ℝ}
    (ho : IsOpen Ω) (hf : ConvexOn ℝ Ω F) (conv : Convex ℝ N) (inc : N ⊆ Ω)
    (ruled : ∀ s t, gridPoint s t ∈ N → ruling t ∈ flatDirectionsOn Ω F (gridPoint s t)) :
    affineOnDoubleRulings N F := by
  intro t
  let S := {s : ℝ | gridPoint s t ∈ N}
  have cs : Convex ℝ S := by
    intro x hx y hy a b ha hb total
    change gridPoint (a*x+b*y) t ∈ N
    have eq : gridPoint (a*x+b*y) t=a • gridPoint x t+b • gridPoint y t := by
      ext j
      fin_cases j <;> simp [gridPoint,PiLp.add_apply,PiLp.smul_apply] <;>
        first | linear_combination -(t*total) | ring
    exact eq.symm ▸ conv hx hy ha hb total
  apply affine_on_preconnected_of_local cs.isPreconnected
  intro c hc
  let x := gridPoint c t
  have xn : x ∈ Ω := inc hc
  obtain ⟨p,hp⟩ := subgradOn_nonempty ho hf xn
  have germ := ruled c t hc
  rw [flatDirectionsOn_eq_lineGerms hf xn hp] at germ
  change ∀ᶠ s : ℝ in 𝓝 0, x+s • ruling t ∈ contactSet Ω F p at germ
  have shift : Tendsto (fun s : ℝ => s-c) (𝓝 c) (𝓝 0) := by
    simpa only [sub_self] using (show Continuous (fun s : ℝ => s-c) by fun_prop).tendsto c
  refine ⟨p (ruling t), F x-c*p (ruling t),?_⟩
  filter_upwards [shift germ] with s contact
  have value := contact_intercept contact (show x ∈ contactSet Ω F p from ⟨xn,hp⟩)
  rw [show x+(s-c) • ruling t=gridPoint s t from grid_affine_move c t s] at value
  have changeSlope := congrArg p (grid_affine_move c t s)
  change p (x+(s-c) • ruling t) = p (gridPoint s t) at changeSlope
  rw [map_add,map_smul,smul_eq_mul] at changeSlope
  change F (gridPoint s t)=_
  linarith

theorem affineRuledWindow_of_flatDirections {Ω N : Set (Space 3)} {F : Space 3 → ℝ}
    (ho : IsOpen Ω) (hf : ConvexOn ℝ Ω F) (conv : Convex ℝ N) (inc : N ⊆ Ω)
    (ruled : ∀ s t, gridPoint s t ∈ N → ruling t ∈ flatDirectionsOn Ω F (gridPoint s t))
    {W : ℝ} (width : 0 < W) (J : Set ℝ)
    (left : ∀ t ∈ J, gridPoint (-W) t ∈ N) (right : ∀ t ∈ J, gridPoint W t ∈ N) :
    AffineRuledWindow Ω N F J W := by
  refine ⟨left,right,fun t tj => ?_⟩
  have center := grid_segment_mem conv width (left t tj) (right t tj) (c:=0)
    (show 0 ∈ Icc (-W) W from ⟨neg_nonpos.mpr width.le,width.le⟩)
  obtain ⟨a,b,aff⟩ := affineOnDoubleRulings_of_flatDirections ho hf conv inc ruled t
  rw [aff _ (left t tj),aff _ (right t tj),aff _ center]
  ring

/-- Full-ball contact classification using only the original flat directions
on the convexity domain. The two clauses are inclusions into and out of
the prescribed one-dimensional double ruling. -/
theorem only_contact_ruling_from_chart_flats {Ω : Set (Space 3)} {F : Space 3 → ℝ} {R t : ℝ}
    (ho : IsOpen Ω) (hf : ConvexOn ℝ Ω F) (inc : ball (0 : Space 3) R ⊆ Ω)
    (ruled : ∀ s u, gridPoint s u ∈ ball (0 : Space 3) R → ruling u ∈ flatDirectionsOn Ω F (gridPoint s u))
    (flat : ∀ y ∈ ball (0 : Space 3) R, height y=0 → ∀ d ∈ flatDirectionsOn Ω F y, d 1=0)
    (center : gridPoint 0 t ∈ ball (0 : Space 3) R) {p : RuledSlope} (pt : p ∈ ruledFiber Ω F t)
    {y : Space 3} (yn : y ∈ ball (0 : Space 3) R) (yc : y ∈ contactSet Ω F p) (level : height y=0) :
    y 1=t := by
  apply only_contact_ruling_of_flats hf inc (affineOnDoubleRulings_of_flatDirections ho hf (convex_ball _ _) inc ruled)
    _ center pt yn yc level
  apply doubleRulingFlats_of_local_flatDirections isOpen_ball
  intro z zn h v hv
  exact flat z zn h v ((flatDirectionsOn_restrict ho hf isOpen_ball inc zn) ▸ hv)

end AFEquality.Parabolic
