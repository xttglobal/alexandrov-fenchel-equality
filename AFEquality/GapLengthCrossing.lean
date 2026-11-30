/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthOrder

/-! Incidence geometry of the tip of a strip, in Cartesian
coordinates (s,x,y) with the common line as the s-axis. A nearby
partner line is parametrized by x. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric
open scoped Topology

/-- Cartesian graph of a partner line, with x as the free coordinate. -/
structure GapPartnerLine where
  axisIntercept : ℝ
  axisSlope : ℝ
  heightIntercept : ℝ
  heightSlope : ℝ

def GapPartnerLine.axis (L : GapPartnerLine) (x : ℝ) := L.axisIntercept + x*L.axisSlope
def GapPartnerLine.heightAt (L : GapPartnerLine) (x : ℝ) := L.heightIntercept + x*L.heightSlope

/-- The same-kind clause of the strip incidence on an open rectangular part
of the strip. A line that crosses this window lies in its plane. -/
def gapStripIncidence (M : Set GapPartnerLine) (h u μ : ℝ) : Prop :=
  ∀ L ∈ M, ∀ x ∈ Ioo 0 μ, L.axis x ∈ Ioo (-h) h → L.heightAt x = u*x → L.heightSlope = u

/-- Partner lines through extreme points on the far edge of a gap.
Continuity of the partner directions gives convergence to the partner
line through the tip. Plane variation on the far edge supplies lines
outside the plane of the gap. -/
structure GapTipLines (M : Set GapPartnerLine) (z u : ℝ) where
  lines : ℕ → GapPartnerLine
  in_family : ∀ n, lines n ∈ M
  tipX : ℕ → ℝ
  tip : ℝ
  positive : 0 < tip
  convergeX : Tendsto tipX atTop (𝓝 tip)
  axisSlope : ℝ
  convergeAxis : Tendsto (fun n => (lines n).axisIntercept) atTop (𝓝 z)
  convergeAxisSlope : Tendsto (fun n => (lines n).axisSlope) atTop (𝓝 axisSlope)
  convergeSlope : Tendsto (fun n => (lines n).heightSlope) atTop (𝓝 u)
  on_edge_plane : ∀ n, (lines n).heightAt (tipX n) = u*tipX n
  tilted : ∀ n, (lines n).heightSlope ≠ u

/-- If another page has a different plane, the line through a point
on the far edge meets that plane at transverse coordinate
`Y*(v-u)/(v-w)`. The strip window forces this coordinate to be
nonpositive for all sufficiently late points on the edge. -/
theorem GapTipLines.crossing_nonpos {M : Set GapPartnerLine} {z u h w μ : ℝ}
    (K : GapTipLines M z u) (inside : z ∈ Ioo (-h) h) (height : 0 < μ)
    (ne : u ≠ w) (window : gapStripIncidence M h w μ) :
    ∀ᶠ n in atTop, (K.lines n).heightSlope ≠ w ∧
      ((K.lines n).heightSlope-u)/((K.lines n).heightSlope-w) ≤ 0 := by
  let X (n : ℕ) := K.tipX n * (((K.lines n).heightSlope-u)/((K.lines n).heightSlope-w))
  have lim : Tendsto X atTop (𝓝 0) := by
    simpa [X,ne] using K.convergeX.mul
      ((K.convergeSlope.sub_const u).div (K.convergeSlope.sub_const w) (sub_ne_zero.mpr ne))
  have ax : Tendsto (fun n => (K.lines n).axis (X n)) atTop (𝓝 z) := by
    simpa [GapPartnerLine.axis] using K.convergeAxis.add (lim.mul K.convergeAxisSlope)
  filter_upwards [K.convergeX.eventually_const_lt K.positive,
    K.convergeSlope.eventually_ne ne,lim.eventually_lt_const height,
    ax (isOpen_Ioo.mem_nhds inside)] with n pos different small inWindow
  refine ⟨different,le_of_not_gt ?_⟩
  intro sign
  have hit : (K.lines n).heightAt (X n) = w*X n := by
    have edge := K.on_edge_plane n
    unfold GapPartnerLine.heightAt at edge ⊢
    dsimp only [X]
    field_simp [sub_ne_zero.mpr different]
    linear_combination ((K.lines n).heightSlope - w) * edge
  exact different (window _ (K.in_family n) _ ⟨mul_pos pos sign,small⟩ inWindow hit)

/-- Two page planes cannot straddle the plane at a third gap start.
The same sequence through its far edge would have to tilt both ways. -/
theorem GapTipLines.no_straddling {M : Set GapPartnerLine} {z u h lo hi : ℝ}
    (K : GapTipLines M z u) (inside : z ∈ Ioo (-h) h) (low : lo < u) (high : u < hi)
    (left : ∃ μ > 0, gapStripIncidence M h lo μ)
    (right : ∃ μ > 0, gapStripIncidence M h hi μ) : False := by
  obtain ⟨m,hm,wm⟩ := left
  obtain ⟨p,hp,wp⟩ := right
  obtain ⟨n,hn⟩ := ((K.crossing_nonpos inside hm low.ne' wm).and
    ((K.crossing_nonpos inside hp high.ne wp).and
      ((K.convergeSlope.eventually_const_lt low).and (K.convergeSlope.eventually_lt_const high)))).exists
  rcases div_nonpos_iff.mp hn.1.2 with a | a <;>
    rcases div_nonpos_iff.mp hn.2.1.2 with b | b <;>
    exact K.tilted n (by linarith [a.1,a.2,b.1,b.2,hn.2.2.1,hn.2.2.2])

/-- On a relatively open set of starts, continuity and twist
produce three distinct planes. The two outer planes contradict the
incidence at the tip of the middle page. -/
theorem no_open_gap_starts {T G : Set ℝ} {θ : ℝ → ℝ} {h : ℝ}
    (P : GapPlaneTrace T θ h) (M : Set GapPartnerLine)
    (windows : ∀ x ∈ T ∩ G, ∃ μ > 0, gapStripIncidence M h (θ x) μ)
    (tips : ∀ z ∈ T ∩ G, Nonempty (GapTipLines M z (θ z)))
    (a b : ℝ) (inside : Ioo a b ⊆ Ioo (-h) h) (meet : (Ioo a b ∩ T).Nonempty) :
    ∃ t ∈ Ioo a b ∩ T, t ∉ G := by
  by_contra! all
  let V := Ioo a b ∩ T
  have pages {x : ℝ} (hx : x ∈ V) : x ∈ T ∩ G := ⟨hx.2,all x hx⟩
  have impossible {x y z : ℝ} (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V)
      (lt₁ : θ x < θ y) (lt₂ : θ y < θ z) : False :=
    (tips y (pages hy)).some.no_straddling (inside hy.1) lt₁ lt₂
      (windows x (pages hx)) (windows z (pages hz))
  obtain ⟨x,hx,y,hy,ord⟩ : ∃ x ∈ V, ∃ y ∈ V, θ x < θ y := by
    obtain ⟨c,hc,d,hd,ne⟩ := P.twist a b meet inside
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨c,hc,d,hd,lt⟩
    · exact ⟨d,hd,c,hc,gt⟩
  obtain ⟨δ,pos,close⟩ := Metric.continuousWithinAt_iff.mp (P.continuous x hx.2)
    (θ y-θ x) (sub_pos.mpr ord)
  let c := max a (x-δ)
  let d := min b (x+δ)
  have xc : x ∈ Ioo c d :=
    ⟨max_lt hx.1.1 (by linarith),lt_min hx.1.2 (by linarith)⟩
  have sub : Ioo c d ⊆ Ioo a b := Ioo_subset_Ioo (le_max_left ..) (min_le_left ..)
  obtain ⟨v,hv,w,hw,diff⟩ := P.twist c d ⟨x,xc,hx.2⟩ (sub.trans inside)
  have below {s : ℝ} (mem : s ∈ Ioo c d ∩ T) : θ s < θ y := by
    have bound := close mem.2 (show dist s x < δ by
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith [mem.1.1,mem.1.2,le_max_right a (x-δ),min_le_right b (x+δ)])
    rw [Real.dist_eq,abs_lt] at bound
    linarith [bound.2]
  have vV : v ∈ V := ⟨sub hv.1,hv.2⟩
  have wV : w ∈ V := ⟨sub hw.1,hw.2⟩
  rcases lt_or_gt_of_ne diff with lt | gt
  · exact impossible vV wV hy lt (below hw)
  · exact impossible wV vV hy gt (below hv)

end AFEquality.Parabolic
