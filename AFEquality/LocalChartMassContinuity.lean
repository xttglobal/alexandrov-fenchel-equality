/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BoundedChartRealization
import AFEquality.BodyChartTestContinuity
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! Weak continuity on interior compact tests of mixed Monge–Ampère measures
for locally uniformly converging arbitrary chart potentials. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set Metric Filter MeasureTheory
open scoped Topology
variable {m : ℕ} (W : MixedChartWindow (m+1)) (i : Fin (m+2))

private theorem compact_representatives_of_limit (F : ℕ → W.Entry) (f : W.Entry)
    (lim : TendstoLocallyUniformlyOn (fun n => (F n).val) f.val atTop W.domain) :
    ∃ S : Set (Body (m+2)), IsCompact S ∧ ∀ᶠ n in atTop,
      ∃ B ∈ S, EqOn (chartFunction i B) (F n).val W.region := by
  obtain ⟨δ,hd,inc⟩ := W.compact.exists_cthickening_subset_open W.isOpen W.subset
  let K := cthickening δ W.region
  have ck : IsCompact K := W.compact.cthickening
  obtain ⟨M,bound⟩ := ck.exists_bound_of_continuousOn ((f.property.continuousOn W.isOpen).mono inc)
  obtain ⟨S,cs,rep⟩ := exists_compact_chart_representatives i W.isOpen W.compact W.nonempty hd
    (show 0 ≤ |M|+1 by positivity) inc
  refine ⟨S,cs,?_⟩
  have unif := (tendstoLocallyUniformlyOn_iff_forall_isCompact W.isOpen).mp lim K inc ck
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp unif 1 zero_lt_one] with n hn
  apply rep _ (F n).property
  intro x hx
  have tri := dist_triangle (0:ℝ) (f.val x) ((F n).val x)
  simp only [dist_zero_left,Real.norm_eq_abs] at tri
  have b := bound x hx
  rw [Real.norm_eq_abs] at b
  linarith [hn x hx,le_abs_self M]

/-- Local uniform convergence in each convex slot implies convergence of the
mixed chart measures on every continuous compactly supported
interior test. The conclusion allows nonsmooth limits and test functions. -/
theorem tendsto_mass_integral_of_locallyUniform
    (F : ℕ → Fin (m+1) → W.Entry) (f : Fin (m+1) → W.Entry)
    (lim : ∀ j, TendstoLocallyUniformlyOn (fun n => (F n j).val) (f j).val atTop W.domain)
    (g : Space (m+1) → ℝ) (cg : Continuous g) (hs : tsupport g ⊆ interior W.region) :
    Tendsto (fun n => ∫ x, g x ∂W.mass i (F n)) atTop (𝓝 (∫ x, g x ∂W.mass i f)) := by
  classical
  have hg : HasCompactSupport g := W.compact.of_isClosed_subset (isClosed_tsupport _) (hs.trans interior_subset)
  have test (v : Fin (m+1) → W.Entry) (D : Fin (m+1) → Body (m+2))
      (rep : ∀ j, EqOn (chartFunction i (D j)) (v j).val W.region) :
      (∫ x, g x ∂W.mass i v) = ∫ x, g x ∂bodyChartMeasure i D := by
    rw [W.mass_eq_restrict_of_representation i v D rep]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hs h)
  choose S compact reps using fun j => W.compact_representatives_of_limit i (fun n => F n j) (f j) (lim j)
  apply tendsto_of_subseq_tendsto
  intro ns nt
  obtain ⟨N,hN⟩ := eventually_atTop.mp (nt.eventually (eventually_all.mpr reps))
  choose B inside agree using fun (k : ℕ) (j : Fin (m+1)) => hN (k+N) (Nat.le_add_left _ _) j
  let V := univ.pi S
  have cV : IsCompact V := isCompact_univ_pi compact
  obtain ⟨D,_,k,hk,conv⟩ := cV.tendsto_subseq (x := B) (fun n j _ => inside n j)
  have time : Tendsto (fun z => ns (k z+N)) atTop atTop :=
    nt.comp ((tendsto_add_atTop_nat N).comp hk.tendsto_atTop)
  have limitrep (j) : EqOn (chartFunction i (D j)) (f j).val W.region := by
    intro x hx
    have body := ((continuous_apply j).tendsto D).comp conv
    have atx := ((continuous_joint_chartFunction i).tendsto (D j,x)).comp (body.prodMk_nhds tendsto_const_nhds)
    apply tendsto_nhds_unique atx
    exact (((lim j).tendsto_at (W.subset hx)).comp time).congr (fun z => (agree (k z) j hx).symm)
  refine ⟨fun z => k z+N,?_⟩
  rw [test f D limitrep]
  exact (((continuous_bodyChartMeasure_test i g cg hg).tendsto D).comp conv).congr
    (fun z => (test _ (B (k z)) (agree (k z))).symm)

end AFEquality.Extrusion.MixedChartWindow
