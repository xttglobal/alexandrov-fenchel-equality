/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NullExtremeInteriorBending
import AFEquality.ChartCompactTestBounds
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Measurability of the chord bending measures in the label, directly from
their defining distributional identity. -/

noncomputable section
namespace AFEquality.Extrusion.PolarPair
open Set Filter MeasureTheory NullExtremeInterior
open scoped ContDiff Topology Manifold

private theorem smooth_open_indicator {U : Set ℝ} (op : IsOpen U) :
    ∃ φ : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (φ n) ∧ HasCompactSupport (φ n) ∧
      tsupport (φ n) ⊆ U ∧ ∀ s, φ n s ∈ Icc 0 1) ∧
      ∀ s, Tendsto (fun n => φ n s) atTop (𝓝 (U.indicator (fun _ => 1) s)) := by
  letI := op.locallyCompactSpace
  let K := fun n => (Subtype.val : U → ℝ) '' compactCovering U n
  have cc (n) : IsCompact (K n) := (isCompact_compactCovering U n).image continuous_subtype_val
  have inc (n) : K n ⊆ U := fun _ ⟨x,_,hx⟩ => hx ▸ x.property
  have one (n : ℕ) : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ U ∧ (∀ s, φ s ∈ Icc 0 1) ∧ ∀ s ∈ K n, φ s = 1 := by
    obtain ⟨L,cl,nh,sub⟩ := exists_compact_between (cc n) op (inc n)
    obtain ⟨φ,yes,no,bound⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
      (𝓘(ℝ,ℝ)) (n:=⊤) (cc n).isClosed nh
    have supp : tsupport (φ : ℝ → ℝ) ⊆ L :=
      closure_minimal (fun x hx => by by_contra out; exact hx (no x out)) cl.isClosed
    exact ⟨φ,φ.contMDiff.contDiff,cl.of_isClosed_subset (isClosed_tsupport _) supp,
      supp.trans sub,bound,yes.self_of_nhdsSet⟩
  choose φ cf cs supp bd on using one
  refine ⟨φ,fun n => ⟨cf n,cs n,supp n,bd n⟩,fun s => ?_⟩
  by_cases hs : s ∈ U
  · rw [indicator_of_mem hs]
    let x : U := ⟨s,hs⟩
    have : x ∈ ⋃ n, compactCovering U n := (iUnion_compactCovering U).symm ▸ mem_univ x
    obtain ⟨j,hj⟩ := mem_iUnion.mp this
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop j] with n hn
    exact (on n s ⟨x,compactCovering_subset U hn hj,rfl⟩).symm
  · rw [indicator_of_notMem hs]
    exact tendsto_const_nhds.congr (fun n =>
      (image_eq_zero_of_notMem_tsupport fun h => hs (supp n h)).symm)

theorem bend_measurable {Y : Type*} [MeasurableSpace Y] {I : Set ℝ} (op : IsOpen I)
    (k : Y → Measure ℝ) [∀ y, IsFiniteMeasure (k y)] (g : Y → ℝ → ℝ)
    (joint : Measurable (fun z : Y × ℝ => g z.1 z.2)) (bend : ∀ y, IsBendOn (g y) I (k y)) :
    Measurable (fun y => (k y).restrict I) := by
  have opens (U : Set ℝ) (hu : IsOpen U) : Measurable (fun y => (k y).restrict I U) := by
    let D := U ∩ I
    have hD : IsOpen D := hu.inter op
    obtain ⟨φ,tests,lim⟩ := smooth_open_indicator hD
    have m (n : ℕ) : Measurable (fun y => ∫ s, φ n s ∂(k y)) := by
      simp_rw [fun y => bend y (φ n) (tests n).1 (tests n).2.1 ((tests n).2.2.1.trans inter_subset_right)]
      have dd := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp (tests n).1).2).2
      exact (joint.mul (dd.continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
    have l (y : Y) : Tendsto (fun n => ∫ s, φ n s ∂(k y)) atTop (𝓝 ((k y).real D)) := by
      rw [← integral_indicator_one hD.measurableSet]
      apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
        (fun n => (tests n).1.continuous.aestronglyMeasurable) (integrable_const _) _ (Eventually.of_forall lim)
      intro n
      filter_upwards with s
      rw [Real.norm_eq_abs,abs_of_nonneg ((tests n).2.2.2 s).1]
      exact ((tests n).2.2.2 s).2
    have realM : Measurable (fun y => (k y).real D) :=
      measurable_of_tendsto_metrizable m (tendsto_pi_nhds.mpr l)
    have eq : (fun y => ENNReal.ofReal ((k y).real D)) = (fun y => (k y).restrict I U) := by
      funext y
      rw [Measure.restrict_apply hu.measurableSet]
      exact ENNReal.ofReal_toReal (measure_ne_top _ _)
    exact eq ▸ realM.ennreal_ofReal
  exact Measurable.measure_of_isPiSystem BorelSpace.measurable_eq isPiSystem_isOpen opens (opens _ isOpen_univ)

end AFEquality.Extrusion.PolarPair
