/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SmoothConvexApproximation
import AFEquality.LocalChartMassContinuity

/-! Smooth convex approximation of an entire first chart slot, and convergence
of its mixed mass against a compactly supported continuous test. -/

noncomputable section
namespace AFEquality
open Set Filter Metric MeasureTheory
open scoped ContDiff Topology
variable {n m : ℕ}

theorem smooth_convex_locallyUniform (f : Space n → ℝ) (cv : ConvexOn ℝ univ f) :
    ∃ g : ℕ → Space n → ℝ, (∀ j, ContDiff ℝ ∞ (g j)) ∧ (∀ j, ConvexOn ℝ univ (g j)) ∧
      TendstoLocallyUniformly g f atTop := by
  let r (j : ℕ) : ℝ := j+1
  choose g smooth convex approx using fun j : ℕ =>
    compact_convex_smooth_approx f cv (isCompact_closedBall (0 : Space n) (r j))
      (show 0 < 1/((j:ℝ)+1) by positivity)
  refine ⟨g,smooth,convex,tendstoLocallyUniformly_iff_forall_isCompact.mpr ?_⟩
  intro K hc
  obtain ⟨R,bound⟩ := hc.isBounded.subset_closedBall 0
  obtain ⟨J,hJ⟩ := exists_nat_gt R
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε ep
  filter_upwards [eventually_ge_atTop J,(tendsto_order.mp tendsto_one_div_add_atTop_nhds_zero_nat).2 ε ep] with j hj small
  intro x hx
  have jj : (J:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
  have radius : R ≤ r j := by dsimp [r]; linarith only [hJ,jj]
  rw [dist_comm]
  exact (show dist (g j x) (f x) ≤ 1/((j:ℝ)+1) from approx j x (closedBall_subset_closedBall radius (bound hx))).trans_lt small

namespace Extrusion.MixedChartWindow
variable (W : MixedChartWindow (m+1)) (i : Fin (m+2)) (B : Fin m → W.Entry)

theorem regularized_first_mass (f : Space (m+1) → ℝ) (cv : ConvexOn ℝ univ f) :
    ∃ G : ℕ → W.Entry, (∀ j, ContDiff ℝ ∞ (G j).val) ∧
      TendstoLocallyUniformly (fun j => (G j).val) f atTop ∧
      ∀ (v : Space (m+1) → ℝ), Continuous v → tsupport v ⊆ interior W.region →
        Tendsto (fun j => ∫ x, v x ∂W.mass i (Fin.cons (G j) B)) atTop
          (𝓝 (∫ x, v x ∂W.mass i (Fin.cons (⟨f,cv.subset (subset_univ _) W.convex⟩ : W.Entry) B))) := by
  obtain ⟨g,smooth,convex,t⟩ := smooth_convex_locallyUniform f cv
  let G := fun j => (⟨g j,(convex j).subset (subset_univ _) W.convex⟩ : W.Entry)
  refine ⟨G,smooth,t,?_⟩
  intro v cont inside
  apply W.tendsto_mass_integral_of_locallyUniform i (fun j => Fin.cons (G j) B) _ _ v cont inside
  intro a
  refine Fin.cases t.tendstoLocallyUniformlyOn (fun j => ?_) a
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε pos x _
  exact ⟨univ,Filter.univ_mem,Filter.Eventually.of_forall fun _ _ _ => by simpa using pos⟩

end Extrusion.MixedChartWindow
end AFEquality
