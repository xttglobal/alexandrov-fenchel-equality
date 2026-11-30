/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.LocalChartMassContinuity
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Compact-set consequences of convergence on interior tests. -/

noncomputable section
namespace AFEquality.Extrusion
open Set Filter MeasureTheory Metric
open scoped Topology Manifold ContDiff

theorem smooth_window_cutoff {n : ℕ} {K O : Set (Space n)} (hc : IsCompact K) (ho : IsOpen O) (inc : K⊆O) :
    ∃ f : Space n → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ O ∧
      (∀ᶠ x in 𝓝ˢ K, f x=1) ∧ ∀ x, f x∈Icc 0 1 := by
  obtain ⟨L,hL,neigh,sub⟩ := exists_compact_between hc ho inc
  obtain ⟨f,oneNear,vanish,bound⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ, Space n)) (n:=⊤) hc.isClosed neigh
  have supp : tsupport (f : Space n → ℝ) ⊆ L :=
    closure_minimal (fun x hx => by by_contra out; exact hx (vanish x out)) hL.isClosed
  exact ⟨f,f.contMDiff.contDiff,hL.of_isClosed_subset (isClosed_tsupport _) supp,supp.trans sub,oneNear,bound⟩

theorem measureReal_le_cutoff_integral {n : ℕ} (μ : Measure (Space n)) [IsFiniteMeasure μ] {K : Set (Space n)}
    (ms : MeasurableSet K) {f : Space n → ℝ} (integr : Integrable f μ) (nn : ∀ x, 0≤f x) (one : ∀ x∈K, 1≤f x) :
    μ.real K ≤ ∫ x, f x ∂μ := by
  rw [← integral_indicator_one ms]
  apply integral_mono ((integrable_const (1:ℝ)).indicator ms) integr
  intro x
  by_cases hx : x∈K
  · simpa [hx] using one x hx
  · simpa [hx] using nn x

namespace MixedChartWindow
variable {m : ℕ} (W : MixedChartWindow (m+1)) (i : Fin (m+2))

/-- A single compact test controls the sequence of masses on K. If the
limiting mixed measure is zero, this upper bound tends to zero. -/
theorem mass_compact_bounds_of_locallyUniform (F : ℕ → Fin (m+1) → W.Entry) (f : Fin (m+1) → W.Entry)
    (lim : ∀ j, TendstoLocallyUniformlyOn (fun n => (F n j).val) (f j).val atTop W.domain)
    {K : Set (Space (m+1))} (ck : IsCompact K) (inc : K⊆interior W.region) :
    (∃ A : ℝ, 0≤A ∧ ∀ n, (W.mass i (F n)).real K≤A) ∧
    (W.mass i f=0 → Tendsto (fun n => (W.mass i (F n)).real K) atTop (𝓝 0)) := by
  obtain ⟨g,cg,hg,sg,one,b⟩ := smooth_window_cutoff ck isOpen_interior inc
  let v (n : ℕ) := ∫ x, g x ∂W.mass i (F n)
  have bounded (n) : (W.mass i (F n)).real K≤v n :=
    measureReal_le_cutoff_integral _ ck.measurableSet (cg.continuous.integrable_of_hasCompactSupport hg)
      (fun x => (b x).1) (fun x hx => (one.self_of_nhdsSet x hx).ge)
  have conv := W.tendsto_mass_integral_of_locallyUniform i F f lim g cg.continuous sg
  obtain ⟨A,hA⟩ := (isBounded_range_of_tendsto v conv).bddAbove
  refine ⟨⟨max 0 A,le_max_left _ _,fun n => (bounded n).trans ((hA (mem_range_self n)).trans (le_max_right _ _))⟩,?_⟩
  intro h
  rw [h,integral_zero_measure] at conv
  exact squeeze_zero (fun _ => ENNReal.toReal_nonneg) bounded conv

end MixedChartWindow
end AFEquality.Extrusion
