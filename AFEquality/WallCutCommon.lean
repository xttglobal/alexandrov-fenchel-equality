/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallCutSeam
import AFEquality.WallEdgeAffinity

/-! Normal tests for a common wall chord in adapted coordinates. -/

noncomputable section
namespace AFEquality.Extrusion.WallCut
open Set MeasureTheory WallEdge MixedChartWindow
open scoped ContDiff

theorem common_chord_secant {P : Set (Space 2)} (op : IsOpen P)
    (T : Space 2 → Space 2 → SignedMeasure (Space 2))
    (symm : ∀ v w, T v w = T w v) (div : ColumnDivergenceFree P T)
    {H : Tensor 2} {U : Space 2 → ℝ} (hess : IsHessianOn H U P) (cu : ConvexOn ℝ P U)
    {k : ℝ} (hk : k ≠ 0)
    (absent : ∀ j : Fin 2, ((T (axis j) (axis 1)).restrict lower).restrict P = 0)
    (leaf : ∀ j : Fin 2, ((T (axis j) (axis 1)).restrict upper).restrict P =
      k • (((cofactor H) 1 j).restrict upper).restrict P)
    {a b z : ℝ} (inside : ∀ s ∈ Icc a b, point s 0 ∈ P) (hz : z ∈ Icc a b) :
    (b-a)*(U (point z 0)-U (point a 0)) = (z-a)*(U (point b 0)-U (point a 0)) :=
  convex_secant_of_normal_row op hess cu (common_normal_tests op T symm div H hk absent leaf) inside hz

end AFEquality.Extrusion.WallCut
