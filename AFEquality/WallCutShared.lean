/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallCutPatch
import AFEquality.WallEdgeLocalCut
import AFEquality.WallChordGeometryBall

/-! Local divergence of the *closed* cut at a shared chord. -/

noncomputable section
namespace AFEquality.Extrusion.WallCut
open Set Metric Filter MeasureTheory Parabolic WallLeaf MixedChartWindow WallEdge
open scoped Topology RealInnerProductSpace

/-- The edge divergence identity, shared-chord case, starting with two
closed flats and the ambient f-vessel. -/
theorem shared_divergence (W : MixedChartWindow 3) (hit : (plane ⁻¹' W.region).Nonempty)
    (g u : W.Entry) (G : Kink W g) {F : Set (Space 2)} (mF : MeasurableSet F)
    {D : Set (Space 3)} (od : IsOpen D) (inside : D ⊆ interior W.region)
    (div : ColumnDivergenceFree D (vessel W g u F))
    {c y n : Space 2} {R : ℝ} (fc : DiscChord c R F y n) (gc : DiscChord c R G.flat y n)
    (pd : plane '' ball c R ⊆ D)
    (kink : ∀ z ∈ ball c R ∩ interior G.flat, {p | innerSL ℝ p ∈ subgradOn W.domain g.val (plane z)} =
      (fun t : ℝ => G.q+t • normal) '' Icc 0 (G.k:ℝ)) :
    ∃ P, IsOpen P ∧ y ∈ P ∧ ColumnDivergenceFree P (wallStress W hit u (F ∩ G.flat)) := by
  let e := chordFrame y n
  let V := sectionWindow W hit
  let U := sectionEntry W hit u
  let A := frameWindow V e
  let f := frameEntry V e U
  let L := F ∩ G.flat
  let J := {x : Space 2 | 0 ≤ x 1}
  have mj : MeasurableSet J := measurableSet_le measurable_const (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.measurable
  have atY : Tendsto e (𝓝 0) (𝓝 y) := (chordFrame_zero y n) ▸ e.continuous.continuousAt
  have near : ∀ᶠ x in 𝓝 (0:Space 2), e x ∈ ball c R ∧
      (e x ∈ F ↔ 0 ≤ x 1) ∧ (e x ∈ G.flat ↔ 0 ≤ x 1) ∧
      (e x ∈ interior G.flat ↔ 0 < x 1) := by
    filter_upwards [atY fc.picture,atY gc.picture] with x fx gx
    have h := chordFrame_height y n fc.unit x
    have le : ⟪n,e x⟫ ≤ ⟪n,y⟫ ↔ 0 ≤ x 1 := by rw [← h]; exact sub_nonneg.symm
    have lt : ⟪n,e x⟫ < ⟪n,y⟫ ↔ 0 < x 1 := by rw [← h]; exact sub_pos.symm
    exact ⟨fx.1,fx.2.1.trans le,gx.2.1.trans le,gx.2.2.1.trans lt⟩
  obtain ⟨r,rp,good⟩ := Metric.mem_nhds_iff.mp near
  let P := ball (0:Space 2) r
  have eP : e '' P ⊆ ball c R := image_subset_iff.mpr (fun x hx => (good hx).1)
  have within : plane '' (e '' P) ⊆ D := (image_mono eP).trans pd
  have inc : P ⊆ interior A.region := interior_maximal
    (fun x hx => show plane (e x) ∈ W.region from interior_subset
      (inside (within (mem_image_of_mem _ (mem_image_of_mem _ hx))))) isOpen_ball
  have sec := physical_common_secants W hit g u G mF fc.unit fc.bound od inside div within
    (fun x hx => (good hx.1).2.1.mpr (show 0<x 1 from hx.2).le)
    (fun x hx => kink _ ⟨(good hx.1).1,(good hx.1).2.2.2.mpr hx.2⟩)
  have d := closed_cut_of_local_secants A 0 f rp inc sec
  have cut := cut_on_ball V U (mF.inter G.measurable_flat) e mj
    (fun x hx => show e x ∈ F ∩ G.flat ↔ x ∈ J from
      ⟨fun hz => (good hx).2.1.mp hz.1,fun h => ⟨(good hx).2.1.mpr h,(good hx).2.2.1.mpr h⟩⟩)
  have framed : ColumnDivergenceFree P (fun v w => rotateStress e (cutCofactor V U L) v w) := by
    apply divergence_of_local_multiple isOpen_ball.measurableSet (Subset.refl P) d (1/2:ℝ) (by norm_num)
    intro v w
    rw [cut,smul_smul]; norm_num; rfl
  refine ⟨e '' P,e.toHomeomorph.isOpenMap P isOpen_ball,
    ⟨0,mem_ball_self rp,chordFrame_zero ..⟩,?_⟩
  apply (rotate_divergence_iff e (cutCofactor V U L)).mp
  rwa [e.injective.preimage_image]

end AFEquality.Extrusion.WallCut
