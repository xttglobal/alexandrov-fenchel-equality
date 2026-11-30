/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.LocalChartRealization
import AFEquality.MixedChartMeasure

/-! Positive local representation of polarized Monge–Ampère mass for arbitrary
finite convex functions on an open convex domain. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory Filter Extrusion
open scoped Topology

theorem subgradOn_eq_of_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω U : Set E} (ho : IsOpen Ω) (hu : IsOpen U) {φ ψ : E → ℝ}
    (hf : ConvexOn ℝ Ω φ) (hg : ConvexOn ℝ U ψ)
    {x : E} (hx : x ∈ Ω) (hx' : x ∈ U) (eq : φ =ᶠ[𝓝 x] ψ) :
    subgradOn Ω φ x = subgradOn U ψ x := by
  ext p
  rw [subgradOn_iff_min,subgradOn_iff_min]
  have agree : (fun z => φ z-p z) =ᶠ[𝓝 x] (fun z => ψ z-p z) := eq.sub EventuallyEq.rfl
  constructor
  · intro h
    exact IsMinOn.of_isLocalMinOn_of_convexOn hx' (((h.isLocalMin (ho.mem_nhds hx)).congr agree).on _)
      (hg.sub (p.toLinearMap.concaveOn hg.1))
  · intro h
    exact IsMinOn.of_isLocalMinOn_of_convexOn hx (((h.isLocalMin (hu.mem_nhds hx')).congr agree.symm).on _)
      (hf.sub (p.toLinearMap.concaveOn hf.1))

theorem mixedMass_eq_of_agree_near {n : ℕ} {Ω U V D : Set (Space n)} (ho : IsOpen Ω)
    (hu : IsOpen U) (hv : IsOpen V) (sΩ : V ⊆ Ω) (sU : V ⊆ U) (sD : D ⊆ V)
    (F G : Fin n → Space n → ℝ) (hf : ∀ j, ConvexOn ℝ Ω (F j)) (hg : ∀ j, ConvexOn ℝ U (G j))
    (hΩ : Convex ℝ Ω) (hU : Convex ℝ U) (agree : ∀ j, EqOn (F j) (G j) V) :
    mixedMongeAmpereMass Ω D F = mixedMongeAmpereMass U D G := by
  classical
  have cv {A : Set (Space n)} (h : Convex ℝ A) (H : Fin n → Space n → ℝ)
      (c : ∀ j, ConvexOn ℝ A (H j)) (I : Finset (Fin n)) : ConvexOn ℝ A (∑ j ∈ I, H j) := by
    induction I using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact convexOn_const (0:ℝ) h
    | insert j I hj ih => rw [Finset.sum_insert hj]; exact (c j).add ih
  unfold mixedMongeAmpereMass
  congr 1
  apply Finset.sum_congr rfl
  intro I _
  congr 1
  unfold mongeAmpereMass
  congr 1
  ext p
  change (∃ x ∈ D, innerSL ℝ p ∈ _) ↔ ∃ x ∈ D, innerSL ℝ p ∈ _
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  have e : (∑ j ∈ I, F j) =ᶠ[𝓝 x] (∑ j ∈ I, G j) := by
    filter_upwards [hv.mem_nhds (sD hx)] with y hy
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => agree j hy
  rw [subgradOn_eq_of_eventuallyEq ho hu (cv hΩ F hf I) (cv hU G hg I) (sΩ (sD hx)) (sU (sD hx)) e]

/-- One finite measure represents the mixed mass on every open subset of a
given relatively compact chart region. Its evaluation also proves local
positivity and monotonicity on those open subsets. -/
theorem local_mixedMass_representation {m : ℕ} (i : Fin (m+2)) {Ω K : Set (Space (m+1))}
    (ho : IsOpen Ω) (hk : IsCompact K) (sub : K ⊆ Ω) (hne : K.Nonempty)
    (F : Fin (m+1) → Space (m+1) → ℝ) (hf : ∀ j, ConvexOn ℝ Ω (F j)) :
    ∃ C : Fin (m+1) → Body (m+2), (∀ j, EqOn (chartFunction i (C j)) (F j) K) ∧
      ∀ D ⊆ interior K, IsOpen D → mixedMongeAmpereMass Ω D F =
        (chartWeightedMeasure i (mixedAreaMeasure C) : Measure _).real (gnomonic i '' D) := by
  choose C _ eq using fun j => exists_body_chart_eqOn i ho hk sub (hf j) hne
  refine ⟨C,eq,?_⟩
  intro D sD hd
  rw [mixedMass_eq_of_agree_near ho isOpen_univ isOpen_interior (interior_subset.trans sub) (subset_univ _)
    sD F (fun j => chartFunction i (C j)) hf (fun j => convexOn_chartFunction i (C j)) (hf 0).1 convex_univ
    (fun j => ((eq j).mono interior_subset).symm)]
  exact mixed_chart_measure_open i C hd

end AFEquality
