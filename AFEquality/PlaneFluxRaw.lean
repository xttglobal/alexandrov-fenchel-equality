/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PlaneFluxSection

/-! The planar flux theorem with a flat-rank hypothesis. Its geometric
hypotheses are imposed on the original flats in the original plane. The
two sector partners can have the same flat line transverse to that
plane. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module MeasureTheory Extrusion Extrusion.WallLeaf RuledQuadric
open scoped Topology

/-- The general two-dimensional flat-rank condition of the planar flux
theorem. The point need not be extreme for the ambient three-entry
tuple. -/
theorem GapNullBall.exclude_plane_at {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x ∈ ball a R) (σ : Equiv.Perm (Fin 3)) (H : Submodule ℝ (Space 3)) (planeDim : finrank ℝ H=2)
    (one : ∀ j : Fin 2, finrank ℝ (gapFlatSpace Ω (planeFluxPartners F σ j) x ⊓ H : Submodule ℝ _) ≤ 1)
    (common : ∀ v ∈ H, v ∈ gapFlatSpace Ω (F (σ 0)) x → v ∈ gapFlatSpace Ω (F (σ 2)) x → v=0)
    (tangent : ∃ δ>0, ∀ y∈ball x δ, y-x∈H → gapFlatSpace Ω (F (σ 1)) y ≤ H) : False := by
  obtain ⟨δ,δp,flat⟩ := tangent
  obtain ⟨e,origin,side⟩ := plane_flux_frame x H planeDim
  let r := min (δ/2) ((R-dist x a)/2)
  have clear : 0 < R-dist x a := sub_pos.mpr (mem_ball.mp hx)
  have pos : 0<r := lt_min (half_pos δp) (half_pos clear)
  have rd : r<δ := (min_le_left ..).trans_lt (half_lt_self δp)
  have rr : r<R-dist x a := (min_le_right ..).trans_lt (half_lt_self clear)
  have distE (z : Space 3) : dist (e z) x=‖z‖ := by rw [← origin,e.isometry.dist_eq,dist_zero_right]
  have close {z : Space 3} (hz : z ∈ closedBall 0 r) : e z ∈ ball a R := by
    apply mem_ball.mpr
    have d := dist_triangle (e z) x a
    rw [distE] at d
    linarith only [d,mem_closedBall_zero_iff.mp hz,rr]
  have fits : e '' ball 0 r ⊆ ball a R := image_subset_iff.mpr (fun _ h => close (ball_subset_closedBall h))
  have disp (z) : e z-x=e.linearIsometryEquiv z := by
    simpa only [origin,vsub_eq_sub,sub_zero] using (e.map_vsub z (0 : Space 3)).symm
  have tang (z : Space 3) (hz : z ∈ ball 0 r) (level : z 0=0) (d : Space 3)
      (aff : e.linearIsometryEquiv d ∈ flatDirectionsOn Ω (F (σ 1)) (e z)) : d 0=0 := by
    have near : e z ∈ ball x δ := mem_ball.mpr ((distE z).symm ▸ (mem_ball_zero_iff.mp hz).trans rd)
    have on : e z-x∈H := (disp z).symm ▸ (side z).mpr level
    exact (side d).mp (flat _ near on (Submodule.subset_span aff))
  let J := planeFluxChart e
  let f := planeFluxPartners F σ
  have zero := S.plane_section_zero σ e pos fits tang
  have j0 : J 0=x := by change e (plane 0)=x; rwa [map_zero]
  have lp (v : Space 2) : J.linear v=e.linearIsometryEquiv (plane v) := rfl
  have inj : Function.Injective J.linear := e.linearIsometryEquiv.injective.comp plane_embedding.injective
  have rangeH : LinearMap.range J.linear ≤ H := by
    rintro _ ⟨v,rfl⟩
    rw [lp]
    exact (side _).mpr (by simp [plane,insertZero])
  have input (j) : ConvexOn ℝ Ω (f j) := S.convex _
  have dom : J '' closedBall 0 r ⊆ Ω := by
    rintro _ ⟨y,hy,rfl⟩
    apply S.contains (ball_subset_closedBall (close (z:=plane y) ?_))
    simpa only [mem_closedBall_zero_iff,plane,norm_insertZero] using hy
  have here : J 0∈Ω := dom (mem_image_of_mem _ (mem_closedBall_self pos.le))
  have ex := plane_flux_extreme_pair S.open_domain input J inj here (by
    intro j
    rw [j0]
    exact (Submodule.finrank_mono (inf_le_inf_left _ rangeH)).trans (one j)) (by
    intro v vr v0 v1
    rw [j0] at v0 v1
    exact common v (rangeH vr) v0 v1)
  have lower := lower_two_open (S.open_domain.preimage J.continuous_of_finiteDimensional) isOpen_ball
    (isCompact_closedBall (0:Space 2) r |>.of_isClosed_subset isClosed_closure (closure_minimal ball_subset_closedBall isClosed_closedBall))
    ((closure_minimal ball_subset_closedBall isClosed_closedBall).trans (image_subset_iff.mp dom))
    (fun j => f j ∘ J) (fun j => (input j).comp_affineMap J) (mem_ball_self pos) ex
  exact lower.ne' zero

/-- Plane-variation form, with rank-one partner lines. This also
excludes two equal partner lines transverse to H. The permutation places
the cut at σ 1. -/
theorem GapNullBall.exclude_tangential_plane_of_transverse {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x ∈ ball a R) (ex : extremeOn Ω F x) (σ : Equiv.Perm (Fin 3)) (H : Submodule ℝ (Space 3))
    (planeDim : finrank ℝ H=2)
    (common : ∀ v ∈ H, v ∈ gapFlatSpace Ω (F (σ 0)) x → v ∈ gapFlatSpace Ω (F (σ 2)) x → v=0)
    (tangent : ∃ δ>0, ∀ y∈ball x δ, y-x∈H → gapFlatSpace Ω (F (σ 1)) y ≤ H) : False :=
  S.exclude_plane_at hx σ H planeDim (fun j =>
    (Submodule.finrank_mono inf_le_left).trans (S.flat_chord hx ex (![σ 0,σ 2] j)).1.le) common tangent

/-- Distinct partner lines have no common nonzero direction in any plane. -/
theorem GapNullBall.exclude_tangential_plane {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x ∈ ball a R) (ex : extremeOn Ω F x) (σ : Equiv.Perm (Fin 3)) (H : Submodule ℝ (Space 3))
    (planeDim : finrank ℝ H=2)
    (distinct : gapFlatSpace Ω (F (σ 0)) x ≠ gapFlatSpace Ω (F (σ 2)) x)
    (tangent : ∃ δ>0, ∀ y∈ball x δ, y-x∈H → gapFlatSpace Ω (F (σ 1)) y ≤ H) : False := by
  apply S.exclude_tangential_plane_of_transverse hx ex σ H planeDim _ tangent
  intro v _ m0 m2
  by_contra nz
  have line (j : Fin 3) (mem : v ∈ gapFlatSpace Ω (F j) x) : ℝ ∙ v=gapFlatSpace Ω (F j) x :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr mem)
      (by rw [(S.flat_chord hx ex j).1,finrank_span_singleton nz])
  exact distinct ((line _ m0).symm.trans (line _ m2))

end AFEquality.Parabolic
