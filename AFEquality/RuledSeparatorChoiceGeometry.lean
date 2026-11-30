/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledSeparatorChoiceCuts
import AFEquality.RuledSlopeCoordinates
import AFEquality.ParabolicBoxMap
import AFEquality.LocalMongeAmpere

/-! The ordered probes and facet windows for subgradients on the
ruled chart. The lateral estimate uses only the contact classification
on the quadric and the two endpoints of the supporting ruling. -/

noncomputable section
namespace AFEquality.Parabolic
open Set
variable {Ω N : Set (Space 3)} {F : Space 3 → ℝ} {J : Set ℝ} {W r : ℝ}

abbrev ruledFiber (Ω : Set (Space 3)) (F : Space 3 → ℝ) (t : ℝ) :=
  subgradOn Ω F (gridPoint 0 t)

/-- The opposite facet slope images. The argument h is the signed
coordinate of the facet, e.g. ±r or ±2r². -/
def boxFacetSlopes (Ω : Set (Space 3)) (F : Space 3 → ℝ) (r : ℝ) (j : Fin 3) (h : ℝ) :=
  subgradientImage Ω {x ∈ parabolicBox r | x j = h} F

private theorem compact_box (r : ℝ) : IsCompact (parabolicBox r) := by
  let w (i : Fin 3) := boxWidth r i
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have eq : parabolicBox r = e '' Icc (-w) w := by
    ext x
    have mem : x ∈ parabolicBox r ↔ ∀ i, |x i| ≤ w i := by
      constructor
      · intro h i
        fin_cases i
        · exact h.1
        · exact h.2.1
        · exact h.2.2
      · exact fun h => ⟨h 0,h 1,h 2⟩
    rw [mem]
    constructor
    · intro h
      exact ⟨e.symm x,⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩,e.apply_symm_apply x⟩
    · rintro ⟨y,hy,rfl⟩ i
      exact abs_le.mpr ⟨hy.1 i,hy.2 i⟩
  exact eq ▸ isCompact_Icc.image e.continuous

theorem compact_boxFacetSlopes (ho : IsOpen Ω) (hf : ConvexOn ℝ Ω F)
    (inc : parabolicBox r ⊆ Ω) (j : Fin 3) (h : ℝ) : IsCompact (boxFacetSlopes Ω F r j h) := by
  let A := {x ∈ parabolicBox r | x j=h}
  have ca : IsCompact A := (compact_box r).inter_right
    (isClosed_eq (PiLp.continuous_apply 2 _ j) continuous_const)
  have c := (compact_subgradOn_graph ho ca (fun x hx => inc hx.1) hf).image continuous_snd
  convert c using 1
  ext p
  constructor
  · rintro ⟨x,hx,hp⟩
    exact ⟨(x,p),⟨hx,hp⟩,rfl⟩
  · rintro ⟨⟨x,q⟩,⟨hx,hq⟩,e⟩
    change q=p at e
    exact ⟨x,hx,e ▸ hq⟩

/-- Two endpoints and their affine midpoint on each double ruling. -/
structure AffineRuledWindow (Ω N : Set (Space 3)) (F : Space 3 → ℝ) (J : Set ℝ) (W : ℝ) : Prop where
  left : ∀ t ∈ J, gridPoint (-W) t ∈ N
  right : ∀ t ∈ J, gridPoint W t ∈ N
  midpoint : ∀ t ∈ J, F (gridPoint (-W) t) + F (gridPoint W t) = 2*F (gridPoint 0 t)

private theorem grid_mid (W t : ℝ) :
    (1/2 : ℝ) • gridPoint (-W) t + (1/2 : ℝ) • gridPoint W t = gridPoint 0 t := by
  ext j
  fin_cases j <;> simp [gridPoint,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem AffineRuledWindow.center (H : AffineRuledWindow Ω N F J W) (cv : Convex ℝ N)
    {t : ℝ} (tj : t ∈ J) : gridPoint 0 t ∈ N := by
  rw [← grid_mid W t]
  exact cv (H.left _ tj) (H.right _ tj) (by norm_num) (by norm_num) (by norm_num)

theorem AffineRuledWindow.contacts (H : AffineRuledWindow Ω N F J W)
    (inc : N ⊆ Ω) {t : ℝ} (tj : t ∈ J) {p : RuledSlope} (hp : p ∈ ruledFiber Ω F t) :
    gridPoint (-W) t ∈ contactSet Ω F p ∧ gridPoint W t ∈ contactSet Ω F p := by
  have ha := inc (H.left t tj)
  have hb := inc (H.right t tj)
  have ad := hp _ ha
  have bd := hp _ hb
  have sum := H.midpoint t tj
  have value := congrArg p (grid_mid W t)
  simp only [map_add,map_smul,smul_eq_mul] at value
  simp only [map_sub] at ad bd
  constructor
  · refine ⟨ha,fun y hy => ?_⟩
    have lower := hp y hy
    rw [map_sub] at lower ⊢
    linarith
  · refine ⟨hb,fun y hy => ?_⟩
    have lower := hp y hy
    rw [map_sub] at lower ⊢
    linarith

/-- The compact graph and both ordered separating probes come directly
from convexity on the chart. -/
def AffineRuledWindow.probes (H : AffineRuledWindow Ω N F J W) (ho : IsOpen Ω)
    (hf : ConvexOn ℝ Ω F) (cv : Convex ℝ N) (inc : N ⊆ Ω) (cj : IsCompact J) (hw : 0 < W) :
    ProbedSlopes J (ruledFiber Ω F) := by
  let v (i : Fin 2) := if i=0 then -W else W
  have ce : Continuous (gridPoint 0) := by unfold gridPoint xyz; fun_prop
  have graph := compact_subgradOn_graph ho (cj.image ce) (fun x ⟨t,tj,e⟩ => e ▸ inc (H.center cv tj)) hf
  let pull (z : Space 3 × RuledSlope) : ℝ × RuledSlope := (z.1 1,z.2)
  have c : Continuous pull := ((PiLp.continuous_apply 2 _ 1).comp continuous_fst).prodMk continuous_snd
  have eq : slopeFamilyGraph J (ruledFiber Ω F) = pull '' {z : Space 3 × RuledSlope |
      z.1 ∈ gridPoint 0 '' J ∧ z.2 ∈ subgradOn Ω F z.1} := by
    ext ⟨t,p⟩
    constructor
    · rintro ⟨tj,hp⟩
      exact ⟨(gridPoint 0 t,p),⟨⟨t,tj,rfl⟩,hp⟩,by simp [pull,gridPoint]⟩
    · rintro ⟨⟨x,q⟩,⟨⟨u,uj,rfl⟩,hq⟩,he⟩
      have e : (u,q)=(t,p) := by simpa [pull,gridPoint] using he
      cases e
      exact ⟨uj,hq⟩
  let read (i : Fin 2) : C(RuledSlope,ℝ) :=
    ⟨fun p => p (probe (v i)),continuous_id.clm_apply continuous_const⟩
  refine ⟨eq ▸ graph.image c,read,?_,?_⟩
  · intro i t u tj uj lt p hp q hq
    have atEnd (s) (sj : s ∈ J) (x) (hx : x ∈ ruledFiber Ω F s) :
        gridPoint (v i) s ∈ contactSet Ω F x := by
      have both := H.contacts inc sj hx
      by_cases h : i=0 <;> simp only [v,h,if_true,if_false] <;> first | exact both.1 | exact both.2
    exact ordered_grid_probes lt (atEnd t tj p hp).1 (atEnd u uj q hq).1
      (atEnd t tj p hp).2 (atEnd u uj q hq).2
  · intro t tj p hp q hq same
    have ep := H.contacts inc tj hp
    have eq' := H.contacts inc tj hq
    have rp := ruling_slope_eq hw ep.1.1 ep.2.1 ep.1.2 ep.2.2
    have rq := ruling_slope_eq hw eq'.1.1 eq'.2.1 eq'.1.2 eq'.2.2
    have lo : p (probe (-W)) = q (probe (-W)) := same 0
    have hi : p (probe W) = q (probe W) := same 1
    rw [← reconstruct_ruled_slope hw t p,lo,hi,rp,← rq,reconstruct_ruled_slope hw]

end AFEquality.Parabolic
