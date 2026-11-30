/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Uniform local Borel-set estimates retain the same constant on a compact set. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]

def EstimateOn (ν : SignedMeasure X) (μ : Measure X) (c : ℝ) (U : Set X) : Prop :=
  ∀ D, MeasurableSet D → D ⊆ U → |ν D| ≤ c*μ.real D

private theorem EstimateOn.union {ν : SignedMeasure X} {μ : Measure X} [IsFiniteMeasure μ]
    {c : ℝ} {U V : Set X} (ms : MeasurableSet U) (h : EstimateOn ν μ c U) (g : EstimateOn ν μ c V) :
    EstimateOn ν μ c (U ∪ V) := by
  intro D hD inc
  have d : Disjoint (D ∩ U) (D \ U) := Set.disjoint_sdiff_right.mono_left inter_subset_right
  have e := h (D ∩ U) (hD.inter ms) inter_subset_right
  have r := g (D \ U) (hD.diff ms) (fun x hx => (inc hx.1).resolve_left hx.2)
  have vs := ν.of_union d (hD.inter ms) (hD.diff ms)
  have mass := measureReal_union (μ:=μ) d (hD.diff ms)
  rw [inter_union_sdiff] at vs mass
  rw [vs,mass,mul_add]
  exact (abs_add_le ..).trans (add_le_add e r)

theorem estimateOn_of_compact_local {ν : SignedMeasure X} {μ : Measure X} [IsFiniteMeasure μ]
    {c : ℝ} {K : Set X} (hc : IsCompact K) (point : ∀ x ∈ K, ∃ U, IsOpen U ∧ x ∈ U ∧ EstimateOn ν μ c U) :
    EstimateOn ν μ c K := by
  classical
  choose U op mem all using fun x : K => point x.val x.property
  have cover : K ⊆ ⋃ x : K, U x := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem _⟩
  obtain ⟨J,cov⟩ := hc.elim_finite_subcover U op cover
  have bound (F : Finset K) : EstimateOn ν μ c (⋃ j ∈ F, U j) := by
    induction F using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty,Set.iUnion_of_empty,iUnion_empty]
      intro D _ sub
      rw [subset_empty_iff.mp sub]
      simp
    | insert j F hj ih =>
      rw [Finset.set_biUnion_insert]
      exact (all j).union (op j).measurableSet ih
  exact fun D hD sub => bound J D hD (sub.trans cov)

theorem setIntegral_difference_constant {μ : Measure X} [IsFiniteMeasure μ] {g : X → ℝ}
    (ig : Integrable g μ) {D : Set X} (ms : MeasurableSet D) {a ε : ℝ}
    (b : ∀ x ∈ D, |g x-a| ≤ ε) :
    |(∫ x in D, g x ∂μ)-a*μ.real D| ≤ ε*μ.real D := by
  have h (x) (hx : x ∈ D) : ‖g x-a‖ ≤ ε := b x hx
  have lim := norm_integral_le_of_norm_le_const (μ:=μ.restrict D)
    (Filter.mem_of_superset (ae_restrict_mem ms) h)
  simpa only [integral_sub ig.integrableOn (integrable_const _), integral_const,smul_eq_mul,
    measureReal_restrict_apply_univ,Real.norm_eq_abs,mul_comm (μ.real D) a] using lim

end AFEquality
