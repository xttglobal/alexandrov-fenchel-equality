/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallCutEdge
import AFEquality.WallChordGeometryKink

/-! Affinity on every closed boundary segment in the ambient ball. -/

noncomputable section
namespace AFEquality.Extrusion.WallCut
open Set Metric MeasureTheory WallLeaf Parabolic MixedChartWindow
open scoped Topology RealInnerProductSpace

theorem wall_boundary_affinity (W : MixedChartWindow 3) (hit : (plane ⁻¹' W.region).Nonempty)
    (u : W.Entry) {F G : Set (Space 2)} {c : Space 2} {R : ℝ}
    (fg : CircleGeneratedFlatInBall c R F) (gg : CircleGeneratedFlatInBall c R G)
    (full : (interior ((F ∩ G) ∩ ball c R)).Nonempty)
    (mL : MeasurableSet (F ∩ G)) (reg : ball c R ⊆ interior (sectionWindow W hit).region)
    (div : ColumnDivergenceFree (ball c R) (wallStress W hit u (F ∩ G)))
    {a b : Space 2} (edge : segment ℝ a b ⊆ frontier (F ∩ G) ∩ ball c R) :
    ∀ t ∈ Icc (0:ℝ) 1, u.val (plane (AffineMap.lineMap a b t)) =
      (1-t)*u.val (plane a)+t*u.val (plane b) := by
  by_cases eq : a=b
  · subst b
    intro t _
    rw [AffineMap.lineMap_same_apply]
    ring
  apply affine_boundary_segment (sectionWindow W hit) (sectionEntry W hit u) mL isOpen_ball reg div
    (edge.trans inter_subset_right)
  intro t ht
  obtain ⟨n,un,_,half,ha,hb⟩ := wall_segment_support fg gg full eq edge (lineMap_mem_openSegment ℝ a b ht)
  exact ⟨n,un,half,ha,hb⟩

end AFEquality.Extrusion.WallCut
