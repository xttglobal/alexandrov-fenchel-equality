/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapStripFamilyWindow

/-! The source-to-obstruction implication for off-quadric strips. The
only local input beyond the single-incidence strips is the flat at their
extreme anchors. No limiting window data are assumed. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter
open scoped Topology

private theorem sheets_of_positive_transverse_stems {R σ δ : ℝ} {E : Set (Space 3)} {F : Space 3 → ℝ}
    (dp : 0<δ) (conv : ConvexOn ℝ (ball 0 R) F)
    (flat : ∀ y ∈ ball (0 : Space 3) R, height y=0 → ∀ v ∈ flatDirectionsOn (ball 0 R) F y, graphRulingDirection 1 y v)
    {w : Space 3} {d : Sphere 3} (inside : w ∈ ball (0 : Space 3) R) (level : height w=0)
    (odd : graphRulingDirection 0 w d.val) (positive : 0<d.val 1)
    (W : ℕ → Space 3) (D : ℕ → Sphere 3) (V : ℕ → ℝ → Sphere 3) (C : ℕ → Fin 10 → ℝ)
    (cw : Tendsto W atTop (𝓝 w)) (cd : Tendsto D atTop (𝓝 d))
    (strips : ∀ n, DoubleChordStrip R σ δ E F (W n) (D n) (V n) (C n))
    (only : ∀ n, ∀ t ∈ Ioo (-δ) δ, ∀ z ∈ flatDirectionsOn (ball 0 R) F (W n+t • (D n).val), ∃ s : ℝ, z=s • (V n t).val) :
    ∃ (p : ℝ×ℝ) (r M : ℝ) (η : ℕ → (ℝ×ℝ) → ℝ), 0<r ∧
      ball (gridPoint p.1 p.2) r ⊆ ball (0 : Space 3) R ∧ LocalRuledSheets (ball (gridPoint p.1 p.2) r) F σ η M := by
  obtain ⟨A,B,L,H,ρ,g,a,b,l,h,left,right,ab,lh,time,sub,clear,margin,patch,oddIn,event⟩ :=
    fixed_window_for_converging_stems dp inside level positive cw cd
  obtain ⟨N,late⟩ := eventually_atTop.mp event
  let m := fun n => N+n
  have mm : StrictMono m := fun _ _ lt => Nat.add_lt_add_left lt N
  have tail (n : ℕ) := late (m n) (Nat.le_add_right N n)
  have cont := conv.continuousOn isOpen_ball
  have uniform := uniform_double_chords_along_odd_segment cont isCompact_Icc (cw.comp mm.tendsto_atTop) (cd.comp mm.tendsto_atTop)
    level odd oddIn (fun n t ti => ((strips (m n)).extreme t (sub ti)).2) flat (V ∘ m)
    (fun n t ti => (strips (m n)).affine t (sub ti))
  obtain ⟨p,r,M,η,_,rp,inc,result⟩ := local_sheets_of_approaching_double_chords conv left right ab lh time sub clear margin
    (W ∘ m) (D ∘ m) (V ∘ m) (C ∘ m) (fun n => strips _) (fun n t ti => only _ t (sub ti))
    (fun n => (tail n).2) (Eventually.of_forall (fun n => (tail n).1)) patch uniform
  exact ⟨p,r,M,η,rp,inc,result⟩

/-- Any sequence of fixed-width off-piece incidence strips approaching
the marked point generates the local signed sheets. The odd
direction is determined by the two flat functions. A reversed stem is
handled by reparametrizing the original square. -/
theorem local_sheets_from_selected_incidence_stems {R σ δ : ℝ} {E : Set (Space 3)} {U F : Space 3 → ℝ}
    (dp : 0<δ) (cu : ConvexOn ℝ (ball 0 R) U) (cf : ConvexOn ℝ (ball 0 R) F)
    (flatU : ∀ y ∈ ball (0 : Space 3) R, height y=0 → ∀ v ∈ flatDirectionsOn (ball 0 R) U y, graphRulingDirection 0 y v)
    (flatF : ∀ y ∈ ball (0 : Space 3) R, height y=0 → ∀ v ∈ flatDirectionsOn (ball 0 R) F y, graphRulingDirection 1 y v)
    {b : Space 3} (inside : b ∈ ball (0 : Space 3) R) (onPiece : height b=0) (room : closedBall b δ ⊆ ball 0 R)
    {Y : ℕ → Space 3} (cy : Tendsto Y atTop (𝓝 b)) (e : ℕ → Sphere 3) (base : ∀ n, lineAffinity R F (Y n) (e n))
    (s : ℕ → ℝ) (bounded : ∀ n, s n ∈ Icc (-δ) δ) (D : ℕ → Sphere 3)
    (stem : ∀ n, lineAffinity R U (Y n+s n • (e n).val) (D n))
    (V : ℕ → ℝ → Sphere 3) (C : ℕ → Fin 10 → ℝ)
    (strips : ∀ n, DoubleChordStrip R σ δ E F (Y n+s n • (e n).val) (D n) (V n) (C n))
    (only : ∀ n, ∀ t ∈ Ioo (-δ) δ, ∀ z ∈ flatDirectionsOn (ball 0 R) F ((Y n+s n • (e n).val)+t • (D n).val),
        ∃ a : ℝ, z=a • (V n t).val) :
    ∃ (p : ℝ×ℝ) (r M : ℝ) (η : ℕ → (ℝ×ℝ) → ℝ), 0<r ∧
      ball (gridPoint p.1 p.2) r ⊆ ball (0 : Space 3) R ∧ LocalRuledSheets (ball (gridPoint p.1 p.2) r) F σ η M := by
  obtain ⟨k,mkW,d,mk,cw,cd,boundedW,level,_,odd⟩ := extract_transverse_stems
    (cu.continuousOn isOpen_ball) (cf.continuousOn isOpen_ball) flatU flatF inside onPiece room cy e base s bounded D stem
  let W := fun n => Y (k n)+s (k n) • (e (k n)).val
  have positive : 0 < |d.val 1| := by rw [odd_direction_second d odd]; positivity
  rcases lt_or_gt_of_ne (abs_pos.mp positive) with neg|pos
  · have alt : graphRulingDirection 0 mkW (oppositeRulingDirection d).val := by
      have h : d.val 0=0 ∧ d.val 2=mkW 0*d.val 1 := by simpa [graphRulingDirection] using odd
      simpa [graphRulingDirection,PiLp.neg_apply,h.1,h.2]
    apply sheets_of_positive_transverse_stems dp cf flatF (room boundedW) level alt (by simpa using neg)
      W (fun n => oppositeRulingDirection (D (k n))) (fun n t => V (k n) (-t)) (C ∘ k) cw
      ((continuous_oppositeRulingDirection.tendsto d).comp cd)
      (fun n => (strips (k n)).reverse)
    intro n t ti z hz
    have ti' : -t ∈ Ioo (-δ) δ := ⟨by linarith [ti.2],by linarith [ti.1]⟩
    exact only (k n) (-t) ti' z (by simpa only [W,oppositeRulingDirection_val,neg_smul,smul_neg] using hz)
  · exact sheets_of_positive_transverse_stems dp cf flatF (room boundedW) level odd pos W (D ∘ k) (V ∘ k)
      (C ∘ k) cw cd (fun n => strips _) (fun n => only _)

end AFEquality.Parabolic
