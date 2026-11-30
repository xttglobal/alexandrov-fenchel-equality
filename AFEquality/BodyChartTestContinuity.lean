/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChartIntegration

/-! Continuity of the mixed chart mass of support functions on compact tests. -/

noncomputable section
namespace AFEquality.Extrusion
open Set Filter MeasureTheory
open scoped Topology
variable {m : ℕ}

/-- A compactly supported Euclidean chart test extends by zero across the
equator, with the same integral against the weighted spherical measure. -/
theorem exists_chart_sphere_test (i : Fin (m+2)) (f : Space (m+1) → ℝ)
    (cf : Continuous f) (hs : HasCompactSupport f) :
    ∃ g : BoundedContinuousFunction (Sphere (m+2)) ℝ, ∀ C : Fin (m+1) → Body (m+2),
      (∫ x, f x ∂bodyChartMeasure i C) = ∫ u, g u ∂(chartWeightedMeasure i (mixedAreaMeasure C)).toMeasure := by
  classical
  let U := range (gnomonic i)
  let F := f ∘ chartInverse i
  let G := U.indicator F
  have op : IsOpen U := (isOpenMap_gnomonic i).isOpen_range
  have gc : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro u
    by_cases hu : u ∈ U
    · have neg : u.val i < 0 := by obtain ⟨x,rfl⟩ := hu; exact (gnomonicHomeomorph i x).property
      have inv : ContinuousAt (chartInverse i) u :=
        ((((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).neg.continuousAt.inv₀
          (neg_ne_zero.mpr neg.ne))).smul ((dropCoordinate i).continuous_of_finiteDimensional.comp continuous_subtype_val).continuousAt
      apply (cf.continuousAt.comp inv).congr_of_eventuallyEq
      filter_upwards [op.mem_nhds hu] with v hv using indicator_of_mem hv F
    · have closed := (hs.image (continuous_gnomonic i)).isClosed
      have outside : u ∈ (gnomonic i '' tsupport f)ᶜ := fun ⟨x,_,he⟩ => hu ⟨x,he⟩
      apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [closed.isOpen_compl.mem_nhds outside] with v hv
      by_cases hvU : v∈U
      · obtain ⟨x,rfl⟩ := hvU
        rw [show G (gnomonic i x)=f x by simp [G,U,F,chartInverse_gnomonic]]
        exact image_eq_zero_of_notMem_tsupport fun hx => hv ⟨x,hx,rfl⟩
      · exact indicator_of_notMem hvU F
  refine ⟨BoundedContinuousFunction.mkOfCompact ⟨G,gc⟩,?_⟩
  intro C
  have mf : Measurable F := cf.measurable.comp (measurable_chartInverse i)
  have inv (x) : F (gnomonic i x) = f x := by simp [F,chartInverse_gnomonic]
  change (∫ x, f x ∂bodyChartMeasure i C) = ∫ u, U.indicator F u ∂_
  simp_rw [← inv]
  rw [← integral_map (continuous_gnomonic i).aemeasurable mf.aestronglyMeasurable,
    bodyChartMeasure,(measurableEmbedding_gnomonic i).map_comap,integral_indicator op.measurableSet]

theorem continuous_bodyChartMeasure_test (i : Fin (m+2)) (f : Space (m+1) → ℝ)
    (cf : Continuous f) (hs : HasCompactSupport f) :
    Continuous (fun C : Fin (m+1) → Body (m+2) => ∫ x, f x ∂bodyChartMeasure i C) := by
  obtain ⟨g,rep⟩ := exists_chart_sphere_test i f cf hs
  apply continuous_iff_continuousAt.mpr
  intro C
  simp_rw [rep]
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (((continuous_chartWeightedMeasure i).comp (continuous_mixedArea_family _ mixedAreaMeasure_represents)).tendsto C) g

end AFEquality.Extrusion
