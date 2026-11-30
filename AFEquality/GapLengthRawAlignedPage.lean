/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawPage

/-! A common quantitative window in adapted page coordinates. The same
length h works for all anchors and all choices of the oriented axes. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Module Extrusion RuledQuadric
open scoped Topology

theorem GapRulingWindow.aligned_page {Ω F a R} {S : GapNullBall Ω F a R} (W : GapRulingWindow S)
    (j k : Fin 3) (kinds : (j=W.permutation 0 ∧ k=W.permutation 1) ∨ (j=W.permutation 1 ∧ k=W.permutation 0))
    {κ η h ℓ : ℝ} (hp : 0<h) (inner : h≤η/16) (outer : η≤κ/8) (window : κ<W.radius)
    (scale : h≤W.edgeRadius/5) (length : ℓ≤W.edgeRadius/8) (short : ℓ≤κ/4) (center : ‖a‖<η/4)
    (ex : extremeOn Ω F 0)
    (horizontal : (gapRuling Ω (F k) 0 : Set (Space 3))=range gapAxis)
    (plane : (gapGraphPartner Ω (F j) 0).heightSlope=0)
    (coord : ∀ x ∈ closedBall a κ, extremeOn Ω F x →
      (gapUnit (gapFlatSpace Ω (F j) x)).val 1 ≠ 0 ∧ 1/2 < |(gapUnit (gapFlatSpace Ω (F k) x)).val 0|)
    (back : ∀ x ∈ ball a η, extremeOn Ω F x → ∀ v : Sphere 3, v.val ∈ gapFlatSpace Ω (F j) x →
      ∃ t ∈ Ioo 0 ℓ, extremeOn Ω F (x+t • v.val))
    (start : ∃ ε>0, ∀ t ∈ Ioo 0 ε, ¬extremeOn Ω F ((gapGraphPartner Ω (F j) 0).point t))
    (variation : ∀ x ∈ closedBall a κ, extremeOn Ω F x → ∀ δ>0, ∃ w ∈ ball x δ,
      w ∈ gapRuling Ω (F k) x ∧ extremeOn Ω F w ∧ gapTangentPlane Ω F j k w ≠ gapTangentPlane Ω F j k x)
    (G : Fin 3 → Space 3 → ℝ) (cont : ∀ i, Continuous (G i)) (agree : ∀ i, EqOn (G i) (F i) (ball a R))
    (ext : ∀ x ∈ ball a R, extremeOn Ω F x → x ∈ functionExtremePoints G) :
    GapLengthPage G (gapGraphExtremes (closedBall a κ) Ω F j) (ball 0 (2*h)) (gapGraphPartner Ω (F j))
      (gapAxialSlope Ω (F k) 1) (gapAxialSlope Ω (F k) 2) h := by
  let K := closedBall a κ
  let E := gapGraphExtremes K Ω F j
  have sub : K ⊆ ball a W.radius := closedBall_subset_ball window
  have zp : (0 : Space 3) ∈ K := by change dist 0 a≤κ; rw [dist_zero_left]; linarith
  have zero : gapAxis 0=0 := by simp [gapAxis,xyz]
  have onAxis (s : ℝ) : ‖gapAxis s‖=|s| := by
    have d : dist (gapAxis s) (gapAxis 0)=|s-0| := gap_axis_distance s 0
    simpa only [zero,dist_zero_right,sub_zero] using d
  have small (s : ℝ) (hs : s ∈ Ioo (-h) h) : dist (gapAxis s) a < η := by
    have tri := dist_triangle (gapAxis s) 0 a
    rw [dist_zero_right,dist_zero_left,onAxis] at tri
    linarith [abs_lt.mpr hs]
  have axisK (s) (hs : s ∈ Ioo (-h) h) : gapAxis s ∈ K := mem_closedBall.mpr (le_of_lt ((small s hs).trans_le (by linarith)))
  have P : GapPageAxis W j k K h := ⟨kinds,hp,sub,zero.symm ▸ ⟨zp,ex,(coord 0 zp ex).1⟩,
    zero.symm ▸ horizontal,zero.symm ▸ plane,fun s hs => ⟨axisK s hs,fun e => (coord _ (axisK s hs) e).1⟩⟩
  let N := ball (0 : Space 3) (2*h)
  have inN (s) (hs : s ∈ Ioo (-h) h) : gapAxis s ∈ N := mem_ball_zero_iff.mpr ((onAxis s).symm ▸
    (show |s|<2*h by linarith [abs_lt.mpr hs]))
  have den (p) (ep : p ∈ E ∩ N) : (gapUnit (gapFlatSpace Ω (F k) p)).val 0≠0 := by
    have bound := (coord p ep.1.1 ep.1.2.1).2
    intro eq; rw [eq,abs_zero] at bound; norm_num at bound
  let D (p : Space 3) := (gapUnit (gapFlatSpace Ω (F k) p)).val
  have within (p) (ep : p ∈ E ∩ N) (s : ℝ) (hs : s ∈ Ioo (-h) h) :
      gapAxialPoint (gapAxialSlope Ω (F k) 1) (gapAxialSlope Ω (F k) 2) p s ∈ K := by
    change gapAxialPoint (fun z => D z 1/D z 0) (fun z => D z 2/D z 0) p s ∈ K
    rw [gapAxialPoint_of_direction D p (den _ ep)]
    have axisBound := (coord p ep.1.1 ep.1.2.1).2
    change 1/2 < |D p 0| at axisBound
    have psmall : ‖p‖<2*h := mem_ball_zero_iff.mp ep.2
    have pcoord : |p 0|≤‖p‖ := PiLp.norm_apply_le p 0
    have sm : |s|<h := abs_lt.mpr hs
    have step : |(s-p 0)/D p 0|<6*h := by
      rw [abs_div,div_lt_iff₀ (by linarith)]
      nlinarith [abs_sub (s) (p 0),mul_pos hp (sub_pos.mpr axisBound)]
    have tri := dist_triangle (p+((s-p 0)/D p 0) • D p) p a
    have shift : dist (p+((s-p 0)/D p 0) • D p) p=|(s-p 0)/D p 0| := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        show ‖D p‖=1 from mem_sphere_zero_iff_norm.mp (gapUnit _).property,mul_one]
    rw [shift] at tri
    have pn := dist_triangle p 0 a
    rw [dist_zero_left,dist_zero_right] at pn
    exact mem_closedBall.mpr (by linarith)
  obtain ⟨ε,ep,empty⟩ := start
  have lines := P.lines N isOpen_ball inN G (fun i => (cont i).continuousOn) agree
    (fun x hx => ext x (W.inside (sub hx))) den
    (fun p ep t ht => ⟨within p ep t ht,fun e => (coord _ (within p ep t ht) e).1⟩)
    ⟨ε,ep,fun t ht e => empty t ht (by simpa [xyz] using e.2.1)⟩
    (fun s hs => variation _ hs.2.1 hs.2.2.1)
  exact P.page N G lines isClosed_closedBall (convex_closedBall a κ) scale den length (fun s hs y hy =>
    interior_maximal ball_subset_closedBall isOpen_ball (show y ∈ ball a κ from
      (dist_triangle y (gapAxis s) a).trans_lt (by linarith [mem_closedBall.mp hy,small s hs.1])))
    (fun s hs => back _ (small s hs.1) hs.2.2.1) (fun q hq _ => variation q hq.1 hq.2.1)

end AFEquality.Parabolic
