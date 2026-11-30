/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallCutShared
import AFEquality.WallCutCorner
import AFEquality.WallCutInterior
import AFEquality.WallStressLocality

/-! The exterior, interior, ordinary edge, shared edge and corner patches
for the two contact vessels on the wall disc. -/

noncomputable section
namespace AFEquality.Extrusion.WallCut
open Set MeasureTheory Metric Filter Parabolic MixedChartWindow WallLeaf
open scoped Topology RealInnerProductSpace

private theorem outside_patch (W : MixedChartWindow 3) (hit : (plane ⁻¹' W.region).Nonempty)
    (u : W.Entry) {L : Set (Space 2)} (mL : MeasurableSet L) {x : Space 2}
    (out : ∀ᶠ z in 𝓝 x, z ∉ L) :
    ∃ P, IsOpen P ∧ x ∈ P ∧ ColumnDivergenceFree P (wallStress W hit u L) := by
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp out
  let P := ball x r
  have empty : P ∩ L = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy => sub hy.1 hy.2
  have zero : ColumnDivergenceFree P (fun _ _ => 0) := by
    intro f hf cf sf j
    simp
  refine ⟨P,isOpen_ball,mem_ball_self rp,divergence_of_local_multiple isOpen_ball.measurableSet
    (Subset.refl P) zero 1 one_ne_zero ?_⟩
  intro v w
  simp only [wallStress,one_smul,VectorMeasure.restrict_smul,VectorMeasure.restrict_zero]
  rw [VectorMeasure.restrict_restrict _ (show MeasurableSet P from isOpen_ball.measurableSet) mL,
    empty,VectorMeasure.restrict_empty,smul_zero]

theorem wall_divergence_on_disc (W : MixedChartWindow 3) (hit : (plane ⁻¹' W.region).Nonempty)
    (f g u : W.Entry) (F : Kink W f) (G : Kink W g) {D : Set (Space 3)} {c : Space 2} {R : ℝ}
    (od : IsOpen D) (inside : D ⊆ interior W.region) (pd : plane '' ball c R ⊆ D)
    (fg : CircleGeneratedFlatInBall c R F.flat) (gg : CircleGeneratedFlatInBall c R G.flat)
    (full : (interior ((F.flat ∩ G.flat) ∩ ball c R)).Nonempty)
    (df : ColumnDivergenceFree D (vessel W g u F.flat))
    (dg : ColumnDivergenceFree D (vessel W f u G.flat)) :
    ColumnDivergenceFree (ball c R) (wallStress W hit u (F.flat ∩ G.flat)) := by
  let L := F.flat ∩ G.flat
  let T := wallStress W hit u L
  let Patch (x : Space 2) := ∃ P, IsOpen P ∧ x ∈ P ∧ ColumnDivergenceFree P T
  have gpatch {y} (yd : y ∈ ball c R) (yg : y ∈ interior G.flat) : Patch y :=
    ⟨_,isOpen_ball.inter isOpen_interior,⟨yd,yg⟩,
      divergence_on_leaf W hit g u G.q G.positive F.measurable_flat G.measurable_flat
        (isOpen_ball.inter isOpen_interior) (inter_subset_right.trans interior_subset) od
        ((image_mono inter_subset_left).trans pd) inside (fun _ h => G.interior_slopes h.2) df⟩
  have fpatch {y} (yd : y ∈ ball c R) (yf : y ∈ interior F.flat) : Patch y := by
    refine ⟨ball c R ∩ interior F.flat,isOpen_ball.inter isOpen_interior,⟨yd,yf⟩,?_⟩
    change ColumnDivergenceFree _ (wallStress W hit u (F.flat ∩ G.flat))
    rw [inter_comm F.flat G.flat]
    exact divergence_on_leaf W hit f u F.q F.positive G.measurable_flat F.measurable_flat
      (isOpen_ball.inter isOpen_interior) (inter_subset_right.trans interior_subset) od
      ((image_mono inter_subset_left).trans pd) inside (fun _ h => F.interior_slopes h.2) dg
  apply WallStress.columnDivergenceFree_of_locally
  intro y yd
  change Patch y
  cases classify_wall_point_in_ball fg gg full yd with
  | outside away => exact outside_patch W hit u (F.measurable_flat.inter G.measurable_flat) away
  | interior _ yg => exact gpatch yd yg
  | fEdge _ _ yg => exact gpatch yd yg
  | gEdge _ yf _ => exact fpatch yd yf
  | shared n fc gc =>
    exact shared_divergence W hit g u G F.measurable_flat od inside df fc gc pd
      (fun _ h => G.interior_slopes h.2)
  | corner n m fc gc angle =>
    obtain ⟨r,rp,sub,sector⟩ := corner_sector_in (isOpen_ball.mem_nhds yd) fc.unit gc.unit angle
      fc.bound gc.bound fc.halfDisk gc.halfDisk
    refine ⟨ball y r,isOpen_ball,mem_ball_self rp,corner_divergence W hit f g u F G fc.unit gc.unit
      angle fc.bound gc.bound od inside (pd (mem_image_of_mem _ yd)) df dg ?_⟩
    apply WallStress.columnDivergenceFree_of_locally
    intro z hz
    have zd := sub hz.1
    by_cases inL : z ∈ L
    · by_cases it : z ∈ interior L
      · exact gpatch zd (interior_mono inter_subset_right it)
      · have front : z ∈ frontier (F.flat ∩ G.flat) := ⟨subset_closure inL,it⟩
        rcases (sector z hz.1).2.2.2.2.mp front with eq | gf | ff
        · exact (hz.2 (mem_singleton_iff.mpr eq)).elim
        · exact gpatch zd gf.2
        · exact fpatch zd ff.2
    · let K := (F.flat ∩ closedBall c R) ∩ (G.flat ∩ closedBall c R)
      have ck : IsClosed K := fg.closedCut.inter gg.closedCut
      have out : z ∉ K := fun h => inL ⟨h.1.1,h.2.1⟩
      apply outside_patch W hit u (F.measurable_flat.inter G.measurable_flat)
      filter_upwards [ck.isOpen_compl.mem_nhds out,isOpen_ball.mem_nhds zd] with p pk pb hp
      exact pk ⟨⟨hp.1,ball_subset_closedBall pb⟩,⟨hp.2,ball_subset_closedBall pb⟩⟩

end AFEquality.Extrusion.WallCut
