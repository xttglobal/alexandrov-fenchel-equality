/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SubgradientSeparators
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.UrysohnsLemma

/-! Construction of separators from disjoint facet slope images, and the
countable exceptional levels from open affine cells. -/

noncomputable section
namespace AFEquality.Separator
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Distance to the lower facet image, scaled by its minimum on the upper
image, gives a Lipschitz separator even if either image is a singleton. -/
theorem globally_lipschitz_separator_of_compact {X : Type*} [MetricSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsCompact B) (sep : Disjoint A B) :
    ∃ (ξ : C(X,ℝ)) (K : NNReal), LipschitzWith K ξ ∧ EqOn ξ 0 A ∧ EqOn ξ 1 B ∧ ∀ z, ξ z ∈ Icc (0:ℝ) 1 := by
  classical
  by_cases na : A.Nonempty
  · by_cases nb : B.Nonempty
    · obtain ⟨b,hb,hm⟩ := hB.exists_isMinOn nb (Metric.continuous_infDist_pt (s := A)).continuousOn
      let δ := Metric.infDist b A
      have pos : 0 < δ := (hA.notMem_iff_infDist_pos na).mp (fun h => Set.disjoint_left.mp sep h hb)
      let L := δ⁻¹ • ContinuousLinearMap.id ℝ ℝ
      let f (z : X) := min (L (Metric.infDist z A)) 1
      have lip : LipschitzWith _ f := (L.lipschitz.comp (Metric.lipschitz_infDist_pt A)).min_const 1
      refine ⟨⟨f,lip.continuous⟩,_,lip,?_,?_,?_⟩
      · intro z hz
        change min (L (Metric.infDist z A)) 1 = 0
        simp [Metric.infDist_zero_of_mem hz]
      · intro z hz
        change min (δ⁻¹ * Metric.infDist z A) 1 = 1
        exact min_eq_right ((inv_mul_cancel₀ pos.ne').symm.le.trans (mul_le_mul_of_nonneg_left (hm hz) (inv_nonneg.mpr pos.le)))
      · intro z
        change min (δ⁻¹ * Metric.infDist z A) 1 ∈ Icc (0:ℝ) 1
        exact ⟨le_min (mul_nonneg (inv_nonneg.mpr pos.le) Metric.infDist_nonneg) zero_le_one,min_le_right ..⟩
    · rw [not_nonempty_iff_eq_empty.mp nb]
      exact ⟨0,0,LipschitzWith.const (0:ℝ),fun _ _ => rfl,eqOn_empty ..,fun _ => ⟨le_rfl,zero_le_one⟩⟩
  · rw [not_nonempty_iff_eq_empty.mp na]
    exact ⟨1,0,LipschitzWith.const (1:ℝ),eqOn_empty ..,fun _ _ => rfl,fun _ => ⟨zero_le_one,le_rfl⟩⟩

theorem lipschitz_separator_of_compact {X : Type*} [MetricSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsCompact B) (sep : Disjoint A B) :
    ∃ ξ : C(X,ℝ), LocallyLipschitz ξ ∧ EqOn ξ 0 A ∧ EqOn ξ 1 B ∧ ∀ z, ξ z ∈ Icc (0:ℝ) 1 := by
  obtain ⟨ξ,K,lip,lo,hi,range⟩ := globally_lipschitz_separator_of_compact hA hB sep
  exact ⟨ξ,lip.locallyLipschitz,lo,hi,range⟩

/-- A continuous separator for the subgradients on two compact facets
that have no common slope. -/
theorem exists_facet_separator {Ω : Set E} (ho : IsOpen Ω) {φ : E → ℝ} (hf : ConvexOn ℝ Ω φ)
    {A B : Set E} (hA : IsCompact A) (hB : IsCompact B) (aΩ : A ⊆ Ω) (bΩ : B ⊆ Ω)
    (no : ∀ a ∈ A, ∀ b ∈ B, Disjoint (subgradOn Ω φ a) (subgradOn Ω φ b)) :
    ∃ ξ : C(E →L[ℝ] ℝ,ℝ), LocallyLipschitz ξ ∧ (∀ x ∈ A, ∀ p ∈ subgradOn Ω φ x, ξ p = 0) ∧
      (∀ x ∈ B, ∀ p ∈ subgradOn Ω φ x, ξ p = 1) ∧ ∀ p, ξ p ∈ Icc (0 : ℝ) 1 := by
  let S (D : Set E) := Prod.snd '' {z : E × (E →L[ℝ] ℝ) | z.1 ∈ D ∧ z.2 ∈ subgradOn Ω φ z.1}
  have a := (compact_subgradOn_graph ho hA aΩ hf).image continuous_snd
  have b := (compact_subgradOn_graph ho hB bΩ hf).image continuous_snd
  have d : Disjoint (S A) (S B) := by
    apply Set.disjoint_left.mpr
    rintro p ⟨⟨x,q⟩,⟨hx,hq⟩,rfl⟩ ⟨⟨y,z⟩,⟨hy,hz⟩,e⟩
    exact Set.disjoint_left.mp (no x hx y hy) hq (e ▸ hz)
  obtain ⟨ξ,lip,h₀,h₁,range⟩ := lipschitz_separator_of_compact a.isClosed b d
  exact ⟨ξ,lip,fun x hx p hp => h₀ ⟨(x,p),⟨hx,hp⟩,rfl⟩,
    fun x hx p hp => h₁ ⟨(x,p),⟨hx,hp⟩,rfl⟩,range⟩

def openCellSlopes (Ω : Set E) (φ : E → ℝ) : Set (E →L[ℝ] ℝ) :=
  {p | ∃ (U : Set E) (b : ℝ), IsOpen U ∧ U.Nonempty ∧ U ⊆ Ω ∧ EqOn φ (fun x => p x+b) U}

private theorem affine_cell_deriv {φ : E → ℝ} {p : E →L[ℝ] ℝ} {U : Set E} {b : ℝ}
    (ho : IsOpen U) (eq : EqOn φ (fun x => p x+b) U) {x : E} (hx : x ∈ U) :
    HasFDerivAt φ p x :=
  (p.hasFDerivAt.add_const b).congr_of_eventuallyEq (Filter.mem_of_superset (ho.mem_nhds hx) fun _ h => eq h)

theorem countable_openCellSlopes (Ω : Set E) (φ : E → ℝ) : (openCellSlopes Ω φ).Countable := by
  obtain ⟨D,hd,dense⟩ := TopologicalSpace.exists_countable_dense E
  apply (hd.image (fderiv ℝ φ)).mono
  rintro p ⟨U,b,ho,hn,_,eq⟩
  obtain ⟨q,hq⟩ := dense.inter_open_nonempty U ho hn
  exact ⟨q,hq.2,(affine_cell_deriv ho eq hq.1).fderiv⟩

/-- At a point in an open affine cell any attained separator value is the
separator value of its open-cell slope. -/
theorem value_on_open_cell {Ω U : Set E} {φ : E → ℝ} {A p : E →L[ℝ] ℝ}
    {b : ℝ} {x : E} (ho : IsOpen U) (hx : x ∈ U) (hΩ : U ⊆ Ω)
    (eq : EqOn φ (fun z => A z+b) U) (hp : p ∈ subgradOn Ω φ x) (ξ : (E →L[ℝ] ℝ) → ℝ) :
    ξ p ∈ ξ '' openCellSlopes Ω φ := by
  have hm : IsLocalMin (fun z => φ z - p z) x := by
    filter_upwards [ho.mem_nhds hx] with z hz
    have h := hp z (hΩ hz)
    rw [map_sub] at h
    change φ x - p x ≤ φ z - p z
    linarith
  have e : A = p := sub_eq_zero.mp (hm.hasFDerivAt_eq_zero ((affine_cell_deriv ho eq hx).sub p.hasFDerivAt))
  exact ⟨A,⟨U,b,ho,⟨x,hx⟩,hΩ,eq⟩,congrArg ξ e⟩

end AFEquality.Separator
