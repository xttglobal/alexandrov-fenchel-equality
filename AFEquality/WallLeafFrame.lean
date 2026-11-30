/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SegmentMeasure

noncomputable section
namespace AFEquality.Extrusion.WallLeaf
open Set

abbrev plane := insertZero (0 : Fin 3)
abbrev projection := dropCoordinate (0 : Fin 3)
abbrev normal : Space 3 := EuclideanSpace.single 0 1

theorem plane_embedding : Topology.IsClosedEmbedding plane := by
  apply Isometry.isClosedEmbedding
  apply AddMonoidHomClass.isometry_of_norm plane
  exact norm_insertZero _

end AFEquality.Extrusion.WallLeaf
