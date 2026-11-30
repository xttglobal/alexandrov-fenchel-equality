/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NullExtremeInteriorChordPatch

/-! A straight-chord chart on two nested transverse disks for the original
function. The inverse is given by the height and the intercept of its ruling. -/

noncomputable section
namespace AFEquality.NullExtremeInterior.ChordPatch
open Set Metric Filter Parabolic
open scoped Topology
variable {Ω : Set (Space 3)} {f : Space 3 → ℝ} (P : ChordPatch Ω f)

def w (y : Space 2) : Space 2 := P.slope (atHeight y 0)
def label (z : Space 3) : Space 2 := project (P.slope z) z

theorem continuous_label : ContinuousOn P.label P.O :=
  continuous_horizontal.continuousOn.sub ((PiLp.continuous_apply 2 _ 2).continuousOn.smul P.continuousSlope)

theorem continuous_w {Y : Set (Space 2)} (base : ∀ y ∈ Y, atHeight y 0 ∈ P.O) : ContinuousOn P.w Y :=
  P.continuousSlope.comp ((continuous_atHeight.comp (continuous_id.prodMk continuous_const)).continuousOn) base

theorem forward_line {y : Space 2} (hy : atHeight y 0 ∈ P.O) (s : ℝ) :
    chartPoint P.w y s ∈ gapRuling Ω f (atHeight y 0) := by
  apply AffineSubspace.mem_mk'.mpr
  rw [P.line _ hy,chartPoint_eq_line]
  exact Submodule.mem_span_singleton.mpr ⟨s,by simp only [w,vsub_eq_sub,add_sub_cancel_left]⟩

private theorem backward_line (z : Space 3) (hz : z ∈ P.O) :
    atHeight (P.label z) 0 ∈ gapRuling Ω f z := by
  apply AffineSubspace.mem_mk'.mpr
  rw [P.line z hz]
  refine Submodule.mem_span_singleton.mpr ⟨-(z 2),?_⟩
  change -(z 2) • atHeight (P.slope z) 1 = atHeight (horizontal z-z 2 • P.slope z) 0-z
  ext k
  fin_cases k <;> simp [atHeight,horizontal]

theorem label_chartPoint {y : Space 2} {s : ℝ} (base : atHeight y 0 ∈ P.O) (hit : chartPoint P.w y s ∈ P.O) :
    P.label (chartPoint P.w y s)=y := by
  have eq := P.along _ base _ hit (P.forward_line base s)
  unfold label project
  rw [eq]
  simp [chartPoint,w]

theorem chartPoint_label {z : Space 3} (hz : z ∈ P.O) (base : atHeight (P.label z) 0 ∈ P.O) :
    chartPoint P.w (P.label z) (z 2)=z := by
  have eq := P.along z hz _ base (P.backward_line z hz)
  change atHeight (P.label z + z 2 • P.slope (atHeight (P.label z) 0)) (z 2) = z
  rw [eq]; simp [label,project]

/-- The larger disk controls the closed horizontal slices. The box of
labels is the smaller disk, and its full chord images stay strictly inside
the larger one. -/
theorem exists_box_radii :
    ∃ a b : ℝ, 0<a ∧ a<b ∧
      (∀ y ∈ closedBall (0 : Space 2) b, ∀ s ∈ Icc (-a) a, atHeight y s ∈ P.O) ∧
      (∀ y ∈ closedBall (0 : Space 2) a, ∀ s ∈ Icc (-a) a, y+s • P.w y ∈ ball 0 b) := by
  have ori : atHeight 0 0=0 := by ext k; fin_cases k <;> simp [atHeight]
  have at0 : (0 : Space 2 × ℝ) ∈ (fun p : Space 2 × ℝ => atHeight p.1 p.2) ⁻¹' P.O := by
    change atHeight 0 0 ∈ P.O; rw [ori]; exact P.center
  obtain ⟨r,rp,hr⟩ := Metric.isOpen_iff.mp (P.openSet.preimage continuous_atHeight) 0 at0
  let b := r/2
  have bp : 0 < b := half_pos rp
  have wc : ContinuousAt P.w 0 := P.continuousSlope.continuousAt (P.openSet.mem_nhds (ori ▸ P.center)) |>.comp
    (continuous_atHeight.comp (continuous_id.prodMk continuous_const)).continuousAt
  have con : ContinuousAt (fun p : Space 2 × ℝ => p.1+p.2 • P.w p.1) 0 := by
    have wcf : ContinuousAt (fun p : Space 2 × ℝ => P.w p.1) 0 :=
      ContinuousAt.comp (f := Prod.fst) (g := P.w) (x := (0 : Space 2 × ℝ)) wc continuous_fst.continuousAt
    exact continuous_fst.continuousAt.add (continuous_snd.continuousAt.smul wcf)
  have close : ∀ᶠ p : Space 2 × ℝ in 𝓝 0, p.1+p.2 • P.w p.1 ∈ ball 0 b :=
    con (isOpen_ball.mem_nhds (by simpa using mem_ball_self (x := (0 : Space 2)) bp))
  obtain ⟨d,dp,hd⟩ := Metric.mem_nhds_iff.mp close
  let a := min d b / 2
  have ap : 0 < a := half_pos (lt_min dp bp)
  have ab : a < b := by dsimp [a]; linarith [min_le_right d b]
  have ad : a < d := by dsimp [a]; linarith [min_le_left d b]
  have absbound {s : ℝ} (hs : s ∈ Icc (-a) a) : dist s 0 ≤ a := by simpa only [Real.dist_eq,sub_zero,abs_le,mem_Icc] using hs
  refine ⟨a,b,ap,ab,?_,?_⟩
  · intro y hy s hs
    apply hr (a := (y,s))
    change max (dist y 0) (dist s 0) < r
    exact max_lt ((mem_closedBall.mp hy).trans_lt (half_lt_self rp)) ((absbound hs).trans_lt (ab.trans (half_lt_self rp)))
  · intro y hy s hs
    apply hd (show (y,s) ∈ ball (0 : Space 2 × ℝ) d from ?_)
    exact max_lt ((mem_closedBall.mp hy).trans_lt ad) ((absbound hs).trans_lt ad)

/-- The chord image is open. Its inverse consists of the label and height. -/
theorem box_image {Y : Set (Space 2)} {I : Set ℝ}
    (base : ∀ y ∈ Y, atHeight y 0 ∈ P.O) (inside : ∀ y ∈ Y, ∀ s ∈ I, chartPoint P.w y s ∈ P.O) :
    (fun p : Space 2 × ℝ => chartPoint P.w p.1 p.2) '' (Y ×ˢ I) =
    P.O ∩ (fun z => (P.label z,z 2)) ⁻¹' (Y ×ˢ I) := by
  ext z
  constructor
  · rintro ⟨⟨y,s⟩,⟨hy,hs⟩,rfl⟩
    refine ⟨inside y hy s hs,?_,?_⟩
    · change P.label (chartPoint P.w y s) ∈ Y
      rwa [P.label_chartPoint (base y hy) (inside y hy s hs)]
    · simpa only [chartPoint,height_atHeight] using hs
  · rintro ⟨hz,hy,hs⟩
    exact ⟨(P.label z,z 2),⟨hy,hs⟩,P.chartPoint_label hz (base _ hy)⟩

theorem open_box_image {Y : Set (Space 2)} {I : Set ℝ} (oy : IsOpen Y) (oi : IsOpen I)
    (base : ∀ y ∈ Y, atHeight y 0 ∈ P.O) (inside : ∀ y ∈ Y, ∀ s ∈ I, chartPoint P.w y s ∈ P.O) :
    IsOpen ((fun p : Space 2 × ℝ => chartPoint P.w p.1 p.2) '' (Y ×ˢ I)) := by
  rw [P.box_image base inside]
  exact (P.continuous_label.prodMk (PiLp.continuous_apply 2 _ 2).continuousOn).isOpen_inter_preimage
    P.openSet (oy.prod oi)

end AFEquality.NullExtremeInterior.ChordPatch
