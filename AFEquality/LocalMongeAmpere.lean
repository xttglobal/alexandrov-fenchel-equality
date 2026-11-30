/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.Subgradients
import AFEquality.MixedVolume
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Convex.Topology

/-! Invariance of the Monge–Ampère mass of an open convex region under a compactly
supported change of convex data. Polarization gives the local replacement for
mixed masses. -/

noncomputable section
namespace AFEquality
open Set Metric MeasureTheory
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def subgradientImage (Ω D : Set E) (φ : E → ℝ) : Set (E →L[ℝ] ℝ) :=
  {p | ∃ x ∈ D, p ∈ subgradOn Ω φ x}

theorem subgradOn_iff_min (Ω : Set E) (φ : E → ℝ) (p : E →L[ℝ] ℝ) (x : E) :
    p ∈ subgradOn Ω φ x ↔ IsMinOn (fun y => φ y-p y) Ω x := by
  rw [isMinOn_iff]
  constructor <;> intro h y hy
  · have hh := h y hy
    rw [map_sub] at hh
    change φ x-p x ≤ φ y-p y
    linarith
  · have hh : φ x-p x ≤ φ y-p y := h y hy
    rw [map_sub]
    linarith

private theorem subgradientImage_change_subset {Ω D K : Set E} (ho : IsOpen Ω) (hd : IsOpen D)
    (cv : Convex ℝ D) (hcl : IsCompact (closure D)) (hin : closure D ⊆ Ω)
    (hk : IsClosed K) (hkd : K ⊆ D) {φ ψ : E → ℝ} (hf : ConvexOn ℝ Ω φ)
    (hg : ConvexOn ℝ Ω ψ) (agree : EqOn φ ψ (Ω \ K)) :
    subgradientImage Ω D φ ⊆ subgradientImage Ω D ψ := by
  rintro p ⟨x,hx,hp⟩
  let f (y : E) := φ y-p y
  let g (y : E) := ψ y-p y
  have hf' : ConvexOn ℝ Ω f := hf.sub (p.toLinearMap.concaveOn hf.1)
  have hg' : ConvexOn ℝ Ω g := hg.sub (p.toLinearMap.concaveOn hg.1)
  have eq : EqOn f g (Ω \ K) := fun _ h => sub_left_inj.mpr (agree h)
  obtain ⟨y,hy,hymin⟩ := hcl.exists_isMinOn ⟨x,subset_closure hx⟩ ((hg'.continuousOn ho).mono hin)
  have localize {z : E} (hz : z ∈ D) (hm : IsMinOn g (closure D) z) : p ∈ subgradOn Ω ψ z := by
    apply (subgradOn_iff_min ..).mpr
    apply IsMinOn.of_isLocalMinOn_of_convexOn (hin (subset_closure hz)) _ hg'
    exact (hm.isLocalMin (Filter.mem_of_superset (hd.mem_nhds hz) subset_closure)).on _
  by_cases hyD : y ∈ D
  · exact ⟨y,hyD,localize hyD hymin⟩
  have hyK : y ∈ Kᶜ := fun h => hyD (hkd h)
  have hseg : y ∈ closure (openSegment ℝ y x) := segment_subset_closure_openSegment (left_mem_segment ..)
  obtain ⟨z,hzK,hzseg⟩ := _root_.mem_closure_iff.mp hseg _ hk.isOpen_compl hyK
  have hz : z ∈ D := interior_subset <| cv.openSegment_closure_interior_subset_interior hy
    (hd.interior_eq.symm ▸ hx) hzseg
  have mx : IsMinOn f Ω x := (subgradOn_iff_min ..).mp hp
  have hs : z ∈ {w ∈ Ω | f w ≤ f y} := (hf'.convex_le (f y)).segment_subset
    ⟨hin hy,le_rfl⟩ ⟨hin (subset_closure hx),mx (hin hy)⟩ (openSegment_subset_segment _ _ _ hzseg)
  have gz : g z ≤ g y := by
    rw [← eq ⟨hs.1,hzK⟩,← eq ⟨hin hy,hyK⟩]
    exact hs.2
  exact ⟨z,hz,localize hz (isMinOn_iff.mpr fun w hw => gz.trans (hymin hw))⟩

/-- The sets of slopes themselves agree. A minimum on the boundary can be moved
inside along a segment toward an old minimizer, staying outside the changed compact set. -/
theorem subgradientImage_eq_of_compact_change {Ω D K : Set E} (ho : IsOpen Ω) (hd : IsOpen D)
    (cv : Convex ℝ D) (hcl : IsCompact (closure D)) (hin : closure D ⊆ Ω)
    (hk : IsCompact K) (hkd : K ⊆ D) {φ ψ : E → ℝ} (hf : ConvexOn ℝ Ω φ)
    (hg : ConvexOn ℝ Ω ψ) (agree : EqOn φ ψ (Ω \ K)) :
    subgradientImage Ω D φ = subgradientImage Ω D ψ :=
  (subgradientImage_change_subset ho hd cv hcl hin hk.isClosed hkd hf hg agree).antisymm
    (subgradientImage_change_subset ho hd cv hcl hin hk.isClosed hkd hg hf agree.symm)

/-- Alexandrov's Monge–Ampère mass on a region, using Lebesgue measure of the subgradient
image in Euclidean coordinates. -/
def mongeAmpereMass {n : ℕ} (Ω D : Set (Space n)) (φ : Space n → ℝ) : ℝ :=
  volume.real {p : Space n | innerSL ℝ p ∈ subgradientImage Ω D φ}

/-- Polarization of the Monge–Ampère mass evaluated on the given region. -/
def mixedMongeAmpereMass {n : ℕ} (Ω D : Set (Space n)) (F : Fin n → Space n → ℝ) : ℝ :=
  (∑ I : Finset (Fin n), (-1 : ℝ) ^ (n-I.card) * mongeAmpereMass Ω D (∑ i ∈ I, F i)) /
    (n.factorial : ℝ)

theorem mixedMongeAmpereMass_eq_of_compact_change {n : ℕ} {Ω D K : Set (Space n)}
    (ho : IsOpen Ω) (hΩ : Convex ℝ Ω) (hd : IsOpen D) (cv : Convex ℝ D)
    (hcl : IsCompact (closure D)) (hin : closure D ⊆ Ω) (hk : IsCompact K) (hkd : K ⊆ D)
    (F G : Fin n → Space n → ℝ) (hf : ∀ i, ConvexOn ℝ Ω (F i)) (hg : ∀ i, ConvexOn ℝ Ω (G i))
    (agree : ∀ i, EqOn (F i) (G i) (Ω \ K)) :
    mixedMongeAmpereMass Ω D F = mixedMongeAmpereMass Ω D G := by
  classical
  have convsum (T : Fin n → Space n → ℝ) (hT : ∀ i, ConvexOn ℝ Ω (T i)) (I : Finset (Fin n)) :
      ConvexOn ℝ Ω (∑ i ∈ I, T i) := by
    induction I using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact convexOn_const (0:ℝ) hΩ
    | insert i I hi ih => rw [Finset.sum_insert hi]; exact (hT i).add ih
  unfold mixedMongeAmpereMass
  congr 1
  apply Finset.sum_congr rfl
  intro I _
  have eq : EqOn (∑ i ∈ I, F i) (∑ i ∈ I, G i) (Ω \ K) := by
    intro x hx
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => agree i hx
  rw [mongeAmpereMass,mongeAmpereMass,subgradientImage_eq_of_compact_change ho hd cv hcl hin hk hkd
    (convsum F hf I) (convsum G hg I) eq]

end AFEquality
