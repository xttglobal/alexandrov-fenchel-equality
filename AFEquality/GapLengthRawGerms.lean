/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawContact
import AFEquality.NullChordDichotomy

/-! The transverse partner exclusion and the full nonextreme common
affine germ in the original chart. This applies to every entry ruling. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Module MeasureTheory Extrusion RuledQuadric
open scoped Topology

theorem GapNullBall.nonextreme_germs {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x ∈ ball a R) (ex : extremeOn Ω F x) (j : Fin 3) {d : Space 3}
    (hdir : d ∈ gapFlatSpace Ω (F j) x) (t : ℝ) (near : dist (x+t • d) x < R-dist x a)
    (nonext : ¬extremeOn Ω F (x+t • d)) :
    ∀ k, ∃ A B : ℝ, (fun s : ℝ => F k (x+s • d)) =ᶠ[𝓝 t] (fun s => A*s+B) := by
  have hz : x+t • d ∈ Ω := S.contains (ball_subset_closedBall (show x+t • d ∈ ball a R from
    (dist_triangle _ x a).trans_lt (by linarith)))
  have onLine : x+t • d ∈ gapRuling Ω (F j) x := AffineSubspace.mem_mk'.mpr (by
    simpa using (gapFlatSpace Ω (F j) x).smul_mem t hdir)
  exact fun k => gap_affine_germ S.open_domain (S.convex k) x d t hz
    (S.nonextreme_on_chord hx ex j onLine near nonext k hdir)

private theorem flat_of_gap_germ {Ω : Set (Space 3)} {f : Space 3 → ℝ}
    (ho : IsOpen Ω) (x d : Space 3) (t : ℝ) (inside : x+t • d ∈ Ω) {A B : ℝ}
    (germ : (fun s : ℝ => f (x+s • d)) =ᶠ[𝓝 t] (fun s => A*s+B)) :
    d ∈ flatDirectionsOn Ω f (x+t • d) := by
  have cont : Continuous (fun s : ℝ => x+s • d) := by fun_prop
  obtain ⟨r,hr,near⟩ := Metric.mem_nhds_iff.mp (germ.and ((ho.preimage cont).mem_nhds inside))
  let h := r/2
  have hpos : 0<h := half_pos hr
  have small : h<r := half_lt_self hr
  have hp := near (show t+h ∈ ball t r by simpa [Real.dist_eq,abs_of_pos hpos] using small)
  have hm := near (show t-h ∈ ball t r by simpa [Real.dist_eq,abs_of_pos hpos] using small)
  have ep : x+t • d+h • d=x+(t+h) • d := by module
  have em : x+t • d-h • d=x+(t-h) • d := by module
  refine ⟨h,hpos,ep.symm ▸ hp.2,em.symm ▸ hm.2,?_⟩
  rw [ep,em]
  have v := germ.self_of_nhds
  change f (x+t • d)=A*t+B at v
  have ap : f (x+(t+h) • d)=A*(t+h)+B := hp.1
  have am : f (x+(t-h) • d)=A*(t-h)+B := hm.1
  linarith only [ap,am,v]

/-- The trace on every compact parameter set within the natural chord
is closed. In particular this gives the closed-trace clause needed by
the first-return construction of the gap-length bound. -/
theorem GapNullBall.closed_trace {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x ∈ ball a R) (ex : extremeOn Ω F x) (j : Fin 3) {d : Space 3}
    (hdir : d ∈ gapFlatSpace Ω (F j) x) (nz : d ≠ 0) {I : Set ℝ} (closed : IsClosed I)
    (room : ∀ t ∈ I, dist (x+t • d) x < R-dist x a) :
    IsClosed (I ∩ {t : ℝ | extremeOn Ω F (x+t • d)}) := by
  classical
  apply closure_subset_iff_isClosed.mp
  intro t ht
  by_contra outside
  have ti := closed.closure_eq ▸ closure_mono (inter_subset_left (s := I) (t := {t : ℝ | extremeOn Ω F (x+t • d)})) ht
  have no : ¬ extremeOn Ω F (x+t • d) := fun e => outside ⟨ti,e⟩
  choose A B germs using S.nonextreme_germs hx ex j hdir t (room t ti) no
  have ev : ∀ᶠ s in 𝓝 t, ∀ k, (fun u : ℝ => F k (x+u • d)) =ᶠ[𝓝 s] (fun u => A k*u+B k) :=
    Filter.eventually_all.mpr (fun k => eventually_eventually_nhds.mpr (germs k))
  have cap := (mem_closure_iff_frequently.mp ht).and_eventually ev
  obtain ⟨s,⟨hs,es⟩,gs⟩ := cap.exists
  have loc : x+s • d ∈ ball a R := (dist_triangle _ x a).trans_lt (by linarith [room s hs])
  have domain := S.contains (ball_subset_closedBall loc)
  have rank := flat_lines_of_null_extreme S.open_domain isOpen_ball ((isCompact_closedBall a R).of_isClosed_subset
    isClosed_closure (closure_minimal ball_subset_closedBall isClosed_closedBall))
    ((closure_minimal ball_subset_closedBall isClosed_closedBall).trans S.contains) F S.convex loc es S.nullity
  exact nz (rank.2 d (fun k => flat_of_gap_germ S.open_domain x d s domain (gs k)))

end AFEquality.Parabolic
