/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallStressFrame
import AFEquality.WallEdgeCorner

/-! Removal of a corner of a planar wall from estimates on the two
edge normals. -/

noncomputable section
namespace AFEquality.WallStress

open Set MeasureTheory Filter Metric
open scoped Topology
open Extrusion.MixedChartWindow

private theorem zero_density_of_quadratic {μ : Measure (Space 2)} {c : Space 2}
    {C : ℝ} (bound : ∀ᶠ r : ℝ in 𝓝[>] 0, μ.real (ball c r) ≤ C*r^2) :
    Tendsto (fun r : ℝ => μ.real (ball c r)/r) (𝓝[>] 0) (𝓝 0) := by
  have lim : Tendsto (fun r : ℝ => C*r) (𝓝[>] 0) (𝓝 0) := by
    have idlim : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x:=C)).mul idlim
  apply squeeze_zero' _ _ lim
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_nonneg measureReal_nonneg (show 0<r from hr).le
  · filter_upwards [self_mem_nhdsWithin,bound] with r hr b
    exact (div_le_iff₀ (show 0<r from hr)).mpr (by simpa [sq,mul_assoc] using b)

/-- The balls and both masses in the hypotheses are for the cut
wall. Each edge may have its own quadratic bound and its own radius. -/
theorem remove_corner_of_two_normals (W : Extrusion.MixedChartWindow 2)
    (i : Fin 3) (B : Fin 1 → W.Entry) (v : Fin 2 → Space 2)
    (ind : LinearIndependent ℝ v) {K D : Set (Space 2)} (ms : MeasurableSet K) (c : Space 2)
    (quadratic : ∀ a, ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      ((W.mass i (Fin.cons (W.rankOneQuadratic (v a)) B)).restrict K).real (ball c r) ≤ C*r^2)
    (punctured : ColumnDivergenceFree (D \ {c}) (cutTensor (fun x y => W.mixedHessianTensor i B x y) K)) :
    ColumnDivergenceFree D (cutTensor (fun x y => W.mixedHessianTensor i B x y) K) := by
  apply WallEdge.column_remove_point c _ _ punctured
  intro a b
  apply corner_density_of_frame W i B v ind c ms
  intro j
  obtain ⟨C,bd⟩ := quadratic j
  exact zero_density_of_quadratic bd

end AFEquality.WallStress
