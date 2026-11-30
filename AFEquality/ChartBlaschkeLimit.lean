/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BoundedChartRealization
import AFEquality.SlopeContinuity
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! Uniform subsequential limits for potentials on an interior compact
window, obtained as support charts of Hausdorff limits. -/

noncomputable section
namespace AFEquality.Extrusion
open Set Filter Metric
open scoped Topology
variable {n : ℕ}

private theorem uniform_chart_of_limit (i : Fin (n+1)) (B : Body (n+1)) (D : ℕ → Body (n+1))
    (lim : Tendsto D atTop (𝓝 B)) {K : Set (Space n)} (hk : IsCompact K) :
    TendstoUniformlyOn (fun j => chartFunction i (D j)) (chartFunction i B) atTop K := by
  let chart (D : Body (n+1)) : C(Space n,ℝ) := ⟨chartFunction i D,
    continuousOn_univ.mp ((convexOn_chartFunction i D).continuousOn isOpen_univ)⟩
  have cont : Continuous chart := ContinuousMap.continuous_of_continuous_uncurry chart (continuous_joint_chartFunction i)
  have ct : Tendsto (fun j => chart (D j)) atTop (𝓝 (chart B)) := (cont.tendsto B).comp lim
  exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp ct K hk

theorem exists_uniform_chart_subsequence (i : Fin (n+1)) {Ω K : Set (Space n)}
    (ho : IsOpen Ω) (hk : IsCompact K) (hne : K.Nonempty) {δ M : ℝ} (hd : 0<δ) (hm : 0≤M)
    (inc : cthickening δ K ⊆ Ω) (F : ℕ → Space n → ℝ) (cv : ∀ k, ConvexOn ℝ Ω (F k))
    (bound : ∀ k x, x∈cthickening δ K → |F k x| ≤ M) :
    ∃ B : Body (n+1), ∃ k : ℕ → ℕ, StrictMono k ∧ TendstoUniformlyOn (F ∘ k) (chartFunction i B) atTop K := by
  obtain ⟨S,cs,all⟩ := exists_compact_chart_representatives i ho hk hne hd hm inc
  choose D mem eq using fun k => all (F k) (cv k) (bound k)
  obtain ⟨B,_,k,hk',lim⟩ := cs.tendsto_subseq mem
  refine ⟨B,k,hk',?_⟩
  exact (uniform_chart_of_limit i B (D ∘ k) lim hk).congr (Eventually.of_forall fun z => eq (k z))

end AFEquality.Extrusion
