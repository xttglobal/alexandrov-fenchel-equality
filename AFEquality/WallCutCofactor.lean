/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallCutVessel
import AFEquality.WallLeafHessian

/-! Identification of the wall tensor with the distributional cofactor. -/

noncomputable section
namespace AFEquality.Extrusion.WallCut
open Set MeasureTheory WallLeaf

theorem wallStress_cofactor (W : MixedChartWindow 3) (hit : (plane ⁻¹' W.region).Nonempty)
    (u : W.Entry) (L : Set (Space 2)) (a b : Fin 2) :
    wallStress W hit u L (WallEdge.axis a) (WallEdge.axis b) =
      WallEdge.restrict (WallEdge.cofactor (planarHessian (sectionWindow W hit) 0
        (sectionEntry W hit u))) L a b := by
  rw [cofactor_planarHessian]
  exact (VectorMeasure.restrict_smul _).symm

end AFEquality.Extrusion.WallCut
