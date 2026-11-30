/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CompactChartChange
import AFEquality.EnvelopeFlatContact
import AFEquality.EnvelopeGluing
import AFEquality.EnvelopeNullMass

/-! A body whose mixed area vanishes in a cap can be replaced locally by
its boundary envelope. At a normal in another slot's support the replacement
has fewer flat directions, and both its mixed and its diagonal area vanish
on the smaller cap. -/

noncomputable section
namespace AFEquality.Extrusion
open Set Metric MeasureTheory
open scoped Classical

theorem envelope_body_replacement_family {m : ℕ} (i : Fin (m+2)) (K L : Body (m+2))
    (C : Fin m → Body (m+2)) {r : ℝ} (hr : 0 < r)
    (null : (mixedAreaMeasure (Fin.cons K C) : Measure _) (gnomonic i '' ball 0 r) = 0)
    (mem : gnomonic i 0 ∈ (mixedAreaMeasure (Fin.cons L C) : Measure _).support) :
    ∃ P : Body (m+2),
      symmetricFlatDirections (chartFunction i P) 0 ⊆ symmetricFlatDirections (chartFunction i K) 0 ∧
      (mixedAreaMeasure (Fin.cons P C) : Measure _) (gnomonic i '' ball 0 (r/2)) = 0 ∧
      (mixedAreaMeasure (fun _ : Fin (m+1) => P) : Measure _) (gnomonic i '' ball 0 (r/2)) = 0 ∧
      ∀ (A : Fin (m+1) → Body (m+2)) (J : Finset (Fin (m+1))), (∀ j ∈ J, A j = K) →
        (mixedAreaMeasure A : Measure _) (gnomonic i '' ball 0 r) = 0 →
        (mixedAreaMeasure (J.piecewise (fun _ => P) A) : Measure _) (gnomonic i '' ball 0 (r/2)) = 0 := by
  classical
  let s := r/2
  let S := sphere (0 : Space (m+1)) s
  let D := closedBall (0 : Space (m+1)) s
  let f := chartFunction i K
  let g := D.piecewise (boundaryEnvelope S f) f
  have hs : 0 < s := by dsimp [s]; positivity
  have small : s < r := by dsimp [s]; linarith
  have inc : D ⊆ ball 0 r := closedBall_subset_ball small
  have hull : convexHull ℝ S = D := convexHull_sphere_eq_closedBall 0 hs.le
  have fc := convexOn_chartFunction i K
  have ct : ContinuousOn f S := (fc.continuousOn isOpen_univ).mono (subset_univ _)
  have gc : ConvexOn ℝ univ g := convexOn_patched_boundaryEnvelope isOpen_univ fc 0 hs (subset_univ _)
  have env (x : Space (m+1)) (hx : x ∈ D) : g x = boundaryEnvelope S f x :=
    piecewise_eq_of_mem _ _ _ hx
  have major (x : Space (m+1)) : f x ≤ g x := by
    by_cases hx : x ∈ D
    · rw [env x hx]
      exact le_boundaryEnvelope (isCompact_sphere 0 s) ct (fc.subset (subset_univ _) (convex_convexHull ..))
        (fun _ _ => le_rfl) (hull.symm ▸ hx)
    · simp [g,hx]
  have same : EqOn f g (ball 0 (r+1) \ ball 0 r) := fun x hx => by
    have out : x ∉ D := fun h => hx.2 (inc h)
    simp [g,out]
  have e : (fun j => chartFunction i ((Fin.cons K C : Fin (m+1) → Body (m+2)) j)) =
      Fin.cons f (fun j => chartFunction i (C j)) := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  have old := (mixed_chart_null_iff i (Fin.cons K C) isOpen_ball).mpr null
  rw [e] at old
  obtain ⟨P,rep,zero,agree⟩ := compact_chart_change_representatives i C f g fc gc hr
    (show r < r+1 by linarith) (fun x _ => major x) same old
  let U := ball (0 : Space (m+1)) r
  have h0 : (0 : Space (m+1)) ∈ U := mem_ball_self hr
  have pc := convexOn_chartFunction i P
  have equal := (agree L 0 h0 mem).trans (rep h0).symm
  have flats := Parabolic.flatDirectionsOn_subset_of_touch (fc.subset (subset_univ U) (convex_ball 0 r))
    (ψ := chartFunction i P) (fun x hx => (major x).trans_eq (rep hx).symm) equal
  rw [flatDirectionsOn_restrict isOpen_univ pc isOpen_ball (subset_univ _) h0,
    flatDirectionsOn_restrict isOpen_univ fc isOpen_ball (subset_univ _) h0,
    flatDirectionsOn_univ,flatDirectionsOn_univ] at flats
  refine ⟨P,flats,measure_mono_null (image_mono (ball_subset_ball small.le)) zero,?_,?_⟩
  ·
    have repE : EqOn (chartFunction i P) (boundaryEnvelope S f) (convexHull ℝ S) := by
      rw [hull]
      exact fun x hx => (rep (inc hx)).trans (env x hx)
    have slopes := boundaryEnvelope_slopes_null (isCompact_sphere 0 s) (NormedSpace.sphere_nonempty.mpr hs.le)
      (subset_univ _) ct repE
    rw [hull] at slopes
    change volume (euclideanSlopes (chartFunction i P) (closedBall 0 s \ sphere 0 s)) = 0 at slopes
    rw [closedBall_sdiff_sphere,diagonal_chart_measure_open i P isOpen_ball] at slopes
    exact (chartWeighted_null_iff i _ _).mp slopes
  · intro A J slots zA
    let A' := J.piecewise (fun _ => P) A
    let F (j : Fin (m+1)) := chartFunction i (A j)
    let G := J.piecewise (fun _ => g) F
    have hF (j) : ConvexOn ℝ univ (F j) := convexOn_chartFunction i _
    have hG (j) : ConvexOn ℝ univ (G j) := by
      by_cases hj : j ∈ J <;> simp [G,hj,gc,hF]
    have agree (j) : EqOn (F j) (G j) (univ \ D) := by
      intro y hy
      by_cases hj : j ∈ J
      · simp [F,G,g,hj,slots j hj,hy.2,f]
      · simp [G,hj]
    have cl : IsCompact (closure U) := (isCompact_closedBall 0 r).of_isClosed_subset isClosed_closure
      (closure_minimal ball_subset_closedBall isClosed_closedBall)
    have mass := mixedMongeAmpereMass_eq_of_compact_change isOpen_univ convex_univ isOpen_ball
      (convex_ball 0 r) cl (subset_univ _) (isCompact_closedBall 0 s) inc F G hF hG agree
    have repG (j) : EqOn (chartFunction i (A' j)) (G j) U := by
      by_cases hj : j ∈ J
      · simpa [A',G,hj] using rep
      · simp [A',G,F,hj,EqOn]
    have toG := mixedMass_eq_of_agree_near isOpen_univ isOpen_univ isOpen_ball (subset_univ _) (subset_univ _)
      (Subset.rfl : U ⊆ U) _ G (fun _ => convexOn_chartFunction i _) hG convex_univ convex_univ repG
    have z := (mixed_chart_null_iff i A isOpen_ball).mpr zA
    have new := (mixed_chart_null_iff i A' isOpen_ball).mp (toG.trans (mass.symm.trans z))
    exact measure_mono_null (image_mono (ball_subset_ball small.le)) new

end AFEquality.Extrusion
