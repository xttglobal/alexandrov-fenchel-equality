/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapOrientedUnits
import AFEquality.RulingGapNormalizedNoGaps

/-! Construction of the fixed-width extreme grid used for the strip families
from the normalized functions and the local lower bound on gap
length. Both families of units are oriented in the original coordinates. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter Module RuledQuadric
open scoped Topology

/-- The pre-quadric incidence grid, with the first
parameter running along the common flat of the two double entries. -/
structure ExtremeRulingGrid (Ω : Set (Space 3)) (G : Fin 3 → Space 3 → ℝ) (r δ : ℝ) (y : Space 3) where
  base : Sphere 3
  odd : ℝ → Sphere 3
  double : ℝ → ℝ → Sphere 3
  base_mem : base.val∈gapFlatSpace Ω (G 1) y
  odd_mem : ∀ s∈Icc (-δ) δ, (odd s).val∈gapFlatSpace Ω (G 0) (y+s • base.val)
  odd_continuous : ContinuousOn odd (Icc (-δ) δ)
  extreme : ∀ s∈Icc (-δ) δ, ∀ t∈Icc (-δ) δ,
    (y+s • base.val)+t • (odd s).val∈{z | extremeOn Ω G z}∩ball 0 r
  double_mem : ∀ s∈Icc (-δ) δ, ∀ t∈Icc (-δ) δ,
    (double s t).val∈gapFlatSpace Ω (G 1) ((y+s • base.val)+t • (odd s).val)
  double_continuous : ∀ s∈Icc (-δ) δ, ContinuousOn (double s) (Icc (-δ) δ)
  transverse : ∀ s∈Icc (-δ) δ, ∀ t∈Icc (-δ) δ, (double s t).val∉ℝ ∙ (odd s).val

private theorem step_dist (x : Space 3) (v : Sphere 3) (t : ℝ) : dist (x+t • v.val) x=|t| := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp v.property,mul_one]

private theorem ruling_step {Ω : Set (Space 3)} {f : Space 3 → ℝ} {x : Space 3} {v : Sphere 3}
    (flat : v.val∈gapFlatSpace Ω f x) (t : ℝ) : x+t • v.val∈gapRuling Ω f x :=
  AffineSubspace.mem_mk'.mpr (by simpa using (gapFlatSpace Ω f x).smul_mem t flat)

/-- For every sufficiently close extreme point the entire square of one
fixed positive width lies in the extreme set, and both unit fields are
continuous on their full closed parameter intervals. -/
theorem NormalizedEnvelope.uniform_extreme_ruling_grids {Ω F R w r} (env : NormalizedEnvelope Ω F R w r)
    {b : Space 3} (bi : b∈ball (0 : Space 3) r) (level : height b=0)
    (gap : localRulingGapBound Ω (fun j => ballEnvelope 0 r (F j)) b) :
    let G := fun j => ballEnvelope 0 r (F j)
    ∃ δ : ℝ, 0<δ ∧ closedBall b δ ⊆ ball 0 r ∧ ∀ y ∈ ball b δ, extremeOn Ω G y →
      Nonempty (ExtremeRulingGrid Ω G r δ y) := by
  let G := fun j => ballEnvelope 0 r (F j)
  let E := {z | extremeOn Ω G z}
  let S := env.gap_null_ball
  obtain ⟨a,ap,an,lines⟩ := env.no_gaps_of_local_bound bi level gap
  obtain ⟨c,cp,cn,orient⟩ := env.oriented_units_near bi level
  obtain ⟨p,pp,pn,pairs⟩ := env.envelope_pair b (env.centered.adapted b (ball_subset_closedBall bi) level)
  let m := min a (min c p)
  let δ := m/4
  have mp : 0<m := lt_min ap (lt_min cp pp)
  have dp : 0<δ := by dsimp [δ]; positivity
  have ma : m≤a := min_le_left _ _
  have mc : m≤c := (min_le_right a _).trans (min_le_left _ _)
  have mp' : m≤p := (min_le_right a _).trans (min_le_right _ _)
  have near : closedBall b δ⊆ball 0 r :=
    (closedBall_subset_ball (by dsimp [δ]; linarith : δ<a)).trans an
  refine ⟨δ,dp,near,?_⟩
  intro y yi ye
  let e := orientedRulingUnit (gapFlatSpace Ω (G 1) y) 0
  let A (s : ℝ) := y+s • e.val
  let D (s : ℝ) := orientedRulingUnit (gapFlatSpace Ω (G 0) (A s)) 1
  let B (s t : ℝ) := A s+t • (D s).val
  let V (s t : ℝ) := orientedRulingUnit (gapFlatSpace Ω (G 1) (B s t)) 0
  have ym : y∈ball b m := (ball_subset_ball (by dsimp [δ]; linarith : δ≤m)) yi
  let I := Icc (-δ) δ
  have base : e.val∈gapFlatSpace Ω (G 1) y := (orient 1).2 y ⟨ye,(ball_subset_ball mc) ym⟩
  have a_dist s (si : s∈I) : dist (A s) b<2*δ := by
    have tri := dist_triangle (A s) y b
    rw [show dist (A s) y=|s| from step_dist ..] at tri
    linarith [abs_le.mpr si,mem_ball.mp yi]
  have a_near s (si : s∈I) : A s∈ball b m := mem_ball.mpr ((a_dist s si).trans_le (by dsimp [δ]; linarith))
  have a_ext s (si : s∈I) : A s∈E := lines y ((ball_subset_ball ma) ym) ye 1 (A s)
    ((ball_subset_ball ma) (a_near s si)) (ruling_step base s)
  have odd s (si : s∈I) : (D s).val∈gapFlatSpace Ω (G 0) (A s) :=
    (orient 0).2 _ ⟨a_ext s si,(ball_subset_ball mc) (a_near s si)⟩
  have b_near s (si : s∈I) t (ti : t∈I) : B s t∈ball b m := by
    have tri := dist_triangle (B s t) (A s) b
    rw [show dist (B s t) (A s)=|t| from step_dist ..] at tri
    apply mem_ball.mpr
    linarith [abs_le.mpr ti,a_dist s si,show m=4*δ by dsimp [δ]; ring]
  have b_ext s (si : s∈I) t (ti : t∈I) : B s t∈E := lines (A s)
    ((ball_subset_ball ma) (a_near s si)) (a_ext s si) 0 (B s t) ((ball_subset_ball ma) (b_near s si t ti))
    (ruling_step (odd s si) t)
  have double s (si : s∈I) t (ti : t∈I) : (V s t).val∈gapFlatSpace Ω (G 1) (B s t) :=
    (orient 1).2 _ ⟨b_ext s si t ti,(ball_subset_ball mc) (b_near s si t ti)⟩
  have a_cont : Continuous A := by dsimp [A]; fun_prop
  have b_cont s : Continuous (B s) := by dsimp [B]; fun_prop
  refine ⟨⟨e,D,V,base,odd,(orient 0).1.comp a_cont.continuousOn
    (fun s si => ⟨a_ext s si,(ball_subset_ball mc) (a_near s si)⟩),
    fun s si t ti => ⟨b_ext s si t ti,cn ((ball_subset_ball mc) (b_near s si t ti))⟩,
    double,fun s si => (orient 1).1.comp (b_cont s).continuousOn
      (fun t ti => ⟨b_ext s si t ti,(ball_subset_ball mc) (b_near s si t ti)⟩),?_⟩⟩
  intro s si t ti parallel
  have eq := (pairs _ ((ball_subset_ball mp') (b_near s si t ti)) (b_ext s si t ti)).2
  have room (x) (xm : x∈ball b m) : x∈ball (0 : Space 3) r := cn ((ball_subset_ball mc) xm)
  have rr : r≤R := by linarith [env.centered.clearance,env.centered.positive]
  have anR := (ball_subset_ball rr) (room _ (a_near s si))
  have bnR := (ball_subset_ball rr) (room _ (b_near s si t ti))
  have near' : dist (B s t) (A s)<R-dist (A s) 0 := by
    have tri := dist_triangle (B s t) 0 (A s)
    rw [dist_comm 0 (A s)] at tri
    linarith [mem_ball.mp (room _ (a_near s si)),mem_ball.mp (room _ (b_near s si t ti)),env.centered.clearance]
  have atB := (S.flat_chord anR (a_ext s si) 0).2.choose_spec (B s t) (ruling_step (odd s si) t) near'
  have oddB : (D s).val∈gapFlatSpace Ω (G 0) (B s t) := atB.1.symm ▸ odd s si
  have common : (V s t).val∈gapFlatSpace Ω (G 0) (B s t) := (Submodule.span_singleton_le_iff_mem ..).mpr oddB parallel
  have nz : (V s t).val≠0 := by intro e; simpa [e] using mem_sphere_zero_iff_norm.mp (V s t).property
  have span (j) (mem : (V s t).val∈gapFlatSpace Ω (G j) (B s t)) :
      ℝ ∙ (V s t).val=gapFlatSpace Ω (G j) (B s t) := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem ..).mpr mem) (by rw [(S.flat_chord bnR (b_ext s si t ti) j).1,finrank_span_singleton nz])
  exact eq ((span 0 common).symm.trans (span 1 (double s si t ti)))

end AFEquality.Parabolic
