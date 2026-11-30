/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapConvergence

/-! Continuity of the reference ruling at its moving second coordinate
and the uniform family-of-chords limit. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric
open scoped Topology

def horizontalRulingChord (R t : ℝ) : Set (Space 3) :=
  {z ∈ closedBall (0 : Space 3) R | z 1=t ∧ z 2=z 0*t}

theorem pieceRulingChord_horizontal {x : Space 3} (level : height x=0) (R : ℝ) :
    pieceRulingChord R 1 x = horizontalRulingChord R (x 1) := by
  have value : x 2=x 0*x 1 := sub_eq_zero.mp level
  ext z
  constructor
  · rintro ⟨inside,t,rfl⟩
    refine ⟨inside,?_,?_⟩ <;> simp [pieceRulingVector,PiLp.add_apply,PiLp.smul_apply,value] <;> ring
  · rintro ⟨inside,one,two⟩
    refine ⟨inside,z 0-x 0,?_⟩
    ext i
    fin_cases i <;> simp [pieceRulingVector,PiLp.add_apply,PiLp.smul_apply,value,one,two] <;> ring

private theorem ruling_ne_zero (t : ℝ) : ruling t≠0 := by
  intro zero
  have e := congrArg (fun x : Space 3 => x 0) zero
  simpa [ruling] using e

private def horizontalUnit (t : ℝ) : Sphere 3 :=
  ⟨‖ruling t‖⁻¹ • ruling t,mem_sphere_zero_iff_norm.mpr (by
    have pos := norm_pos_iff.mpr (ruling_ne_zero t)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne'])⟩

private theorem horizontalUnit_cont : Continuous horizontalUnit := by
  apply Continuous.subtype_mk
  have c : Continuous ruling := by unfold ruling xyz; fun_prop
  exact (c.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (ruling_ne_zero t))).smul c

private theorem coordinate_chord (R t : ℝ) :
    ballLineChord R (gridPoint 0 t) (horizontalUnit t) = horizontalRulingChord R t := by
  have dir : graphRulingDirection 1 (gridPoint 0 t) (horizontalUnit t).val := by
    simp [graphRulingDirection,horizontalUnit,ruling,gridPoint,PiLp.smul_apply,mul_comm]
  rw [ballLineChord_eq_pieceRulingChord R 1 _ dir,pieceRulingChord_horizontal (by simp [height,gridPoint])]
  simp [gridPoint]

theorem tendsto_horizontal_ruling_chords {R t : ℝ} {T : ℕ → ℝ} (ct : Tendsto T atTop (𝓝 t))
    (inside : gridPoint 0 t ∈ ball (0 : Space 3) R) (seq : ∀ n, gridPoint 0 (T n) ∈ ball (0 : Space 3) R) :
    Tendsto (fun n => hausdorffDist (horizontalRulingChord R (T n)) (horizontalRulingChord R t)) atTop (𝓝 0) := by
  have grid : Continuous (fun s => gridPoint 0 s) := by unfold gridPoint xyz; fun_prop
  have h := tendsto_ball_line_chords seq inside ((grid.tendsto t).comp ct) ((horizontalUnit_cont.tendsto t).comp ct)
  simpa only [Function.comp_apply,coordinate_chord] using h

/-- Comparison to the canonical ruling at the second coordinate of each
moving base point. The base points themselves may be off the quadric. -/
theorem affine_chords_tendsto_moving_ruling {R : ℝ} {F : Space 3 → ℝ} {X : ℕ → Space 3}
    {x : Space 3} (cont : ContinuousOn F (ball 0 R)) (cx : Tendsto X atTop (𝓝 x))
    (inside : x ∈ ball (0 : Space 3) R) (level : height x=0) (seq : ∀ n, X n ∈ ball (0 : Space 3) R)
    (flat : ∀ d ∈ flatDirectionsOn (ball 0 R) F x, graphRulingDirection 1 x d)
    (V : ℕ → Sphere 3) (aff : ∀ n, ∃ a b : ℝ, ∀ t, X n+t • (V n).val ∈ ball 0 R →
      F (X n+t • (V n).val)=a*t+b) :
    Tendsto (fun n => hausdorffDist (ballLineChord R (X n) (V n)) (horizontalRulingChord R (X n 1))) atTop (𝓝 0) := by
  have fixed := affine_chords_tendsto_piece_ruling cont cx inside seq 1 flat V aff
  rw [pieceRulingChord_horizontal level] at fixed
  have ct : Tendsto (fun n => X n 1) atTop (𝓝 (x 1)) := ((PiLp.continuous_apply 2 _ 1).tendsto x).comp cx
  have move := tendsto_horizontal_ruling_chords ct (grid_center_mem_ball inside) (fun n => grid_center_mem_ball (seq n))
  have rev : Tendsto (fun n => hausdorffDist (horizontalRulingChord R (x 1)) (horizontalRulingChord R (X n 1))) atTop (𝓝 0) := by
    simpa only [hausdorffDist_comm (s:=horizontalRulingChord R (x 1))] using move
  apply squeeze_zero (fun _ => hausdorffDist_nonneg) (fun n => hausdorffDist_triangle ?_)
  · simpa only [zero_add] using fixed.add rev
  · exact hausdorffEDist_ne_top_of_nonempty_of_bounded
      ⟨X n,(ball_subset_closedBall (seq n)),0,by simp⟩
      ⟨x,ball_subset_closedBall inside,rfl,sub_eq_zero.mp level⟩
      (isBounded_closedBall.subset (fun _ h => h.1)) (isBounded_closedBall.subset (fun _ h => h.1))

/-- Uniform closeness of all the double chords above one converging
family of odd line segments. The limit of the odd segment lies on the
quadric by its direction. Compactness of its parameter interval
upgrades the pointwise closed-chord convergence to a uniform estimate. -/
theorem uniform_double_chords_along_odd_segment {R : ℝ} {F : Space 3 → ℝ}
    (cont : ContinuousOn F (ball 0 R)) {I : Set ℝ} (compact : IsCompact I)
    {W : ℕ → Space 3} {D : ℕ → Sphere 3} {w : Space 3} {d : Sphere 3}
    (cw : Tendsto W atTop (𝓝 w)) (cd : Tendsto D atTop (𝓝 d))
    (level : height w=0) (odd : graphRulingDirection 0 w d.val)
    (inside : ∀ t ∈ I, w+t • d.val ∈ ball (0 : Space 3) R)
    (seq : ∀ n, ∀ t ∈ I, W n+t • (D n).val ∈ ball (0 : Space 3) R)
    (flat : ∀ y ∈ ball (0 : Space 3) R, height y=0 → ∀ v ∈ flatDirectionsOn (ball 0 R) F y, graphRulingDirection 1 y v)
    (V : ℕ → ℝ → Sphere 3)
    (aff : ∀ n, ∀ t ∈ I, ∃ a b : ℝ, ∀ h, (W n+t • (D n).val)+h • (V n t).val ∈ ball 0 R →
      F ((W n+t • (D n).val)+h • (V n t).val)=a*h+b) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ∀ t ∈ I, hausdorffDist
      (ballLineChord R (W n+t • (D n).val) (V n t)) (horizontalRulingChord R ((W n+t • (D n).val) 1)) < ε := by
  intro ε positive
  by_contra fail
  obtain ⟨k,mk,bad⟩ := extraction_of_frequently_atTop (not_eventually.mp fail)
  have choose (n) := not_forall.mp (bad n)
  choose T h using choose
  have select (n) := Classical.not_imp.mp (h n)
  obtain ⟨t,tin,j,mj,ct⟩ := compact.tendsto_subseq (fun n => (select n).1)
  let m := k ∘ j
  have cm := (mk.comp mj).tendsto_atTop
  have directions : Tendsto (fun n => (D (m n)).val) atTop (𝓝 d.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp (cd.comp cm)
  have anchors : Tendsto (fun n => W (m n)+T (j n) • (D (m n)).val) atTop (𝓝 (w+t • d.val)) :=
    (cw.comp cm).add (ct.smul directions)
  have circle := inside t tin
  have converge := affine_chords_tendsto_moving_ruling cont anchors circle (ruling_direction_stays_on_graph level odd t)
    (fun n => seq (m n) _ (select (j n)).1) (flat _ circle (ruling_direction_stays_on_graph level odd t))
    (fun n => V (m n) (T (j n))) (fun n => aff _ _ (select (j n)).1)
  obtain ⟨n,tiny⟩ := (converge.eventually_lt_const positive).exists
  exact (select (j n)).2 tiny

end AFEquality.Parabolic
