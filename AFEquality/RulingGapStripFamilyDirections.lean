/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapStripFamily

/-! Extraction of the odd stems at the selected parameters, identification
of the limiting directions from the convex functions, and the
nonvanishing second-coordinate width of the resulting strips. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter
open scoped Topology

/-- The unit odd direction has the claimed second coordinate in absolute
value, with no orientation choice needed. -/
theorem odd_direction_second {w : Space 3} (d : Sphere 3) (odd : graphRulingDirection 0 w d.val) :
    |d.val 1| = 1/√(1+(w 0)^2) := by
  have od : d.val 0=0 ∧ d.val 2=w 0*d.val 1 := by simpa [graphRulingDirection] using odd
  have norm := EuclideanSpace.real_norm_sq_eq d.val
  rw [mem_sphere_zero_iff_norm.mp d.property,Fin.sum_univ_three,od.1,od.2] at norm
  have pos : 0<1+(w 0)^2 := by positivity
  have root := Real.sq_sqrt pos.le
  have sq : (|d.val 1| * √(1+(w 0)^2))^2=1^2 := by rw [mul_pow,sq_abs,root]; nlinarith only [norm]
  apply (eq_div_iff (Real.sqrt_pos.mpr pos).ne').mpr
  exact (sq_eq_sq₀ (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) zero_le_one).mp sq

/-- After selecting just one interior parameter in each incidence square,
the corresponding anchors and stem directions converge along a common
subsequence. Both limiting ruling claims follow by applying the flat
direction hypotheses to the limits of the lines of affinity. -/
theorem extract_transverse_stems {R δ : ℝ} {U F : Space 3 → ℝ}
    (cu : ContinuousOn U (ball 0 R)) (cf : ContinuousOn F (ball 0 R))
    (flatU : ∀ p ∈ ball (0 : Space 3) R, height p=0 → ∀ v ∈ flatDirectionsOn (ball 0 R) U p, graphRulingDirection 0 p v)
    (flatF : ∀ p ∈ ball (0 : Space 3) R, height p=0 → ∀ v ∈ flatDirectionsOn (ball 0 R) F p, graphRulingDirection 1 p v)
    {b : Space 3} (inside : b ∈ ball (0 : Space 3) R) (onPiece : height b=0) (room : closedBall b δ ⊆ ball 0 R)
    {Y : ℕ → Space 3} (cy : Tendsto Y atTop (𝓝 b)) (e : ℕ → Sphere 3) (base : ∀ n, lineAffinity R F (Y n) (e n))
    (S : ℕ → ℝ) (bounded : ∀ n, S n ∈ Icc (-δ) δ) (D : ℕ → Sphere 3)
    (stem : ∀ n, lineAffinity R U (Y n+S n • (e n).val) (D n)) :
    ∃ (k : ℕ → ℕ) (w : Space 3) (d : Sphere 3), StrictMono k ∧
      Tendsto (fun n => Y (k n)+S (k n) • (e (k n)).val) atTop (𝓝 w) ∧ Tendsto (D ∘ k) atTop (𝓝 d) ∧
      w ∈ closedBall b δ ∧ height w=0 ∧ w 1=b 1 ∧ graphRulingDirection 0 w d.val := by
  let K := Icc (-δ) δ ×ˢ (univ : Set (Sphere 3))
  have compact : IsCompact K := isCompact_Icc.prod isCompact_univ
  obtain ⟨⟨s,v⟩,member,k,mk,limit⟩ := compact.tendsto_subseq
    (x:=fun n => (S n,e n)) (fun n => ⟨bounded n,mem_univ _⟩)
  have cs : Tendsto (S ∘ k) atTop (𝓝 s) := (continuous_fst.tendsto (s,v)).comp limit
  have cv : Tendsto (e ∘ k) atTop (𝓝 v) := (continuous_snd.tendsto (s,v)).comp limit
  have cb := cy.comp mk.tendsto_atTop
  have on := flatF b inside onPiece _ (flat_direction_of_chord_limit isOpen_ball cf cb cv inside (fun n => base _))
  let w := b+s • v.val
  have cw : Tendsto (fun n => Y (k n)+S (k n) • (e (k n)).val) atTop (𝓝 w) :=
    cb.add (cs.smul (continuous_subtype_val.continuousAt.tendsto.comp cv))
  have wd : w ∈ closedBall b δ := by
    apply mem_closedBall.mpr
    rw [dist_eq_norm,show w-b=s • v.val by dsimp [w]; abel,norm_smul,Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp v.property,mul_one]
    exact abs_le.mpr member.1
  have onW : height w=0 := ruling_direction_stays_on_graph onPiece on s
  have coordinate : w 1=b 1 := by
    have zero : v.val 1=0 := (show v.val 1=0 ∧ v.val 2=b 1*v.val 0 by simpa [graphRulingDirection] using on).1
    simp [w,PiLp.add_apply,PiLp.smul_apply,zero]
  obtain ⟨d,_,j,mj,cd⟩ := (isCompact_univ : IsCompact (univ : Set (Sphere 3))).tendsto_subseq
    (x:=D ∘ k) (fun _ => mem_univ _)
  have anchors := cw.comp mj.tendsto_atTop
  have dir := flatU _ (room wd) onW _ (flat_direction_of_chord_limit isOpen_ball cu anchors cd (room wd) (fun n => stem _))
  exact ⟨k ∘ j,w,d,mk.comp mj,anchors,cd,wd,onW,coordinate,dir⟩

/-- Orientation-free form of the width statement. The choice of signs of
the lifted odd directions can be kept from the original incidence grids. -/
theorem transverse_line_covers_interval_abs {t d δ : ℝ} (width : 0<δ) (slope : d≠0)
    {W : ℕ → Space 3} {D : ℕ → Sphere 3} (centers : Tendsto (fun n => W n 1) atTop (𝓝 t))
    (directions : Tendsto (fun n => (D n).val 1) atTop (𝓝 d)) :
    ∀ᶠ n in atTop, Icc (t-δ*|d|/2) (t+δ*|d|/2) ⊆ (fun s : ℝ => (W n+s • (D n).val) 1) '' Ioo (-δ) δ := by
  rcases lt_or_gt_of_ne slope with neg|pos
  · let opp (n) : Sphere 3 := ⟨-(D n).val,mem_sphere_zero_iff_norm.mpr (by rw [norm_neg,mem_sphere_zero_iff_norm.mp (D n).property])⟩
    have cd : Tendsto (fun n => (opp n).val 1) atTop (𝓝 (-d)) := directions.neg
    have cover := transverse_line_covers_interval width (neg_pos.mpr neg) centers cd
    filter_upwards [cover] with n good
    intro x hx
    rw [abs_of_neg neg] at hx
    obtain ⟨s,si,sx⟩ := good hx
    refine ⟨-s,⟨by linarith [si.2],by linarith [si.1]⟩,?_⟩
    simpa [opp,neg_smul,smul_neg] using sx
  · simpa [abs_of_pos pos] using transverse_line_covers_interval width pos centers directions

end AFEquality.Parabolic
