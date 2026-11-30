/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.LocalChartMassContinuity
import AFEquality.WallLeaf
import Mathlib.Topology.UrysohnsLemma

/-! Comparison on the coincidence set of two ordered convex entries. On
the boundary of a kinked flat this gives a one-sided version of the leaf
identity, including the edges and their endpoints. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace NNReal ENNReal
variable {m : ℕ} (W : MixedChartWindow (m+1)) (i : Fin (m+2))

private theorem mass_eq_on_germs (B : Fin m → W.Entry) (f h : W.Entry)
    {E : Set (Space (m+1))} (me : MeasurableSet E) (inc : E ⊆ interior W.region)
    (eq : ∀ x ∈ E, f.val =ᶠ[𝓝 x] h.val) :
    W.mass i (Fin.cons f B) E = W.mass i (Fin.cons h B) E := by
  unfold mass
  rw [Measure.restrict_apply me,inter_eq_left.mpr inc,Measure.restrict_apply me,inter_eq_left.mpr inc]
  apply bodyChartMeasure_eq_of_slopeFibers
  intro j x hx
  refine Fin.cases ?_ (fun _ => rfl) j
  simp only [Function.comp_apply,Fin.cons_zero]
  rw [WallLeaf.representative_fiber W i f (inc hx),WallLeaf.representative_fiber W i h (inc hx),
    subgradOn_eq_of_eventuallyEq W.isOpen W.isOpen f.property h.property
      (W.subset (interior_subset (inc hx))) (W.subset (interior_subset (inc hx))) (eq x hx)]

/-- For any partners, replacing an entry by a convex minorant decreases
the mixed measure on the full coincidence set. -/
theorem mass_minorant_on_contact (B : Fin m → W.Entry) (f h : W.Entry)
    (below : ∀ x ∈ W.domain, h.val x ≤ f.val x)
    {E : Set (Space (m+1))} (me : MeasurableSet E) (inc : E ⊆ interior W.region)
    (touch : EqOn h.val f.val E) :
    W.mass i (Fin.cons h B) E ≤ W.mass i (Fin.cons f B) E := by
  classical
  obtain ⟨δ,_,pos,lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let F (j : ℕ) : W.Entry := ⟨_,(f.property.add_const (-δ j)).sup h.property⟩
  let μ (g : W.Entry) := W.mass i (Fin.cons g B)
  have approx : TendstoLocallyUniformlyOn (fun j => (F j).val) f.val atTop W.domain := by
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hp
    filter_upwards [lim.eventually_lt_const hp] with j hj
    intro x hx
    rw [Real.dist_eq]
    change |f.val x - max (f.val x + -δ j) (h.val x)| < ε
    have lo := le_max_left (f.val x + -δ j) (h.val x)
    have hi : max (f.val x + -δ j) (h.val x) ≤ f.val x :=
      max_le (by linarith [pos j]) (below x hx)
    rw [abs_of_nonneg (sub_nonneg.mpr hi)]
    linarith
  have same (K : Set (Space (m+1))) (hk : K ⊆ E) (ck : IsCompact K) (j : ℕ) :
      μ (F j) K = μ h K := by
    apply W.mass_eq_on_germs i B (F j) h ck.measurableSet (hk.trans inc)
    intro x hx
    have xd := W.subset (interior_subset (inc (hk hx)))
    have cf := (f.property.continuousOn W.isOpen).continuousAt (W.isOpen.mem_nhds xd)
    have ch := (h.property.continuousOn W.isOpen).continuousAt (W.isOpen.mem_nhds xd)
    have near := (cf.add continuousAt_const).eventually_lt ch (show f.val x + -δ j < h.val x by
      rw [touch (hk hx)]; linarith [pos j])
    exact near.mono fun _ hstrict => max_eq_right hstrict.le
  change μ h E ≤ μ f E
  rw [me.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top (μ h) E),E.measure_eq_iInf_isOpen (μ f)]
  refine iSup₂_le fun K hk => iSup_le fun ck => le_iInf₂ fun U hu => le_iInf fun ou => ?_
  let O := U ∩ interior W.region
  have oo : IsOpen O := ou.inter isOpen_interior
  obtain ⟨D,cd,nd,sub⟩ := exists_compact_between ck oo (subset_inter (hk.trans hu) (hk.trans inc))
  obtain ⟨g,one,off,cg,bounds⟩ := exists_continuous_one_zero_of_isCompact ck
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr nd)
  have supp : tsupport (g : Space (m+1) → ℝ) ⊆ D := closure_minimal
    (fun x hx => by by_contra out; exact hx (off (show x ∉ interior D from fun ht => out (interior_subset ht))))
    cd.isClosed
  have tend := W.tendsto_mass_integral_of_locallyUniform i (fun j => Fin.cons (F j) B)
    (Fin.cons f B) (fun k => Fin.cases approx (fun b => by
      apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
      exact Metric.tendstoUniformlyOn_iff.mpr (fun ε he => Eventually.of_forall
        (fun j x _ => by simpa using he))) k) g g.continuous ((supp.trans sub).trans inter_subset_right)
  apply (ENNReal.toReal_le_toReal (measure_ne_top (μ h) K) (measure_ne_top (μ f) U)).mp
  change (μ h).real K ≤ (μ f).real U
  apply le_trans (b := ∫ x, g x ∂(μ f))
  · apply ge_of_tendsto' tend
    intro j
    rw [measureReal_def,← same K hk ck j]
    change (μ (F j)).real K ≤ ∫ x, g x ∂(μ (F j))
    rw [← integral_indicator_one ck.measurableSet]
    apply integral_mono ((integrable_const (1:ℝ)).indicator ck.measurableSet)
      (g.continuous.integrable_of_hasCompactSupport cg)
    intro x
    by_cases hK : x ∈ K
    · simp [hK,one hK]
    · simpa [hK] using (bounds x).1
  · rw [← integral_indicator_one ou.measurableSet]
    apply integral_mono (g.continuous.integrable_of_hasCompactSupport cg)
      ((integrable_const (1:ℝ)).indicator ou.measurableSet)
    intro x
    by_cases hx : x ∈ U
    · simpa [hx] using (bounds x).2
    · simp [hx,image_eq_zero_of_notMem_tsupport (fun h => hx ((sub (supp h)).1))]

end AFEquality.Extrusion.MixedChartWindow
