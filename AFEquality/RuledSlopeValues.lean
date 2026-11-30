/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledSlopeCoordinates
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The separator values on a doubly ruled piece have zero planar/volume
measure. The parameter is kept among the ordered probe coordinates, so
that the inverse frame may vary with the ruling. -/

noncomputable section
namespace AFEquality.Parabolic
open Set MeasureTheory Filter Separator
open scoped Topology

private theorem null_ordered_decoded_fibres {ι : Type*} [Fintype ι] (G : ℝ → Set (ι → ℝ))
    (order : ∀ s t, s<t → ∀ a ∈ G s, ∀ b ∈ G t, a ≤ b)
    (decode : (ι → ℝ) → ℝ × ℝ) (lip : LocallyLipschitz decode) (null : ∀ t, volume (decode '' G t)=0) :
    volume (⋃ t, decode '' G t) = 0 := by
  classical
  let P (i : ι) (t : ℝ) := (fun a : ι → ℝ => a i) '' G t
  let J (i : ι) := {t | ∃ a ∈ P i t, ∃ b ∈ P i t, a<b}
  have count (i : ι) : (J i).Countable := by
    apply countable_separated_jumps
    intro s t diff
    rcases lt_or_gt_of_ne diff with lt | gt
    · left; rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩; exact order s t lt a ha b hb i
    · right; rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩; exact order t s gt b hb a ha i
  let bad := ⋃ i, J i
  have countable : bad.Countable := countable_iUnion count
  let C := ⋃ t ∉ bad, G t
  have chain : ∀ a ∈ C, ∀ b ∈ C, a ≤ b ∨ b ≤ a := by
    intro a ha b hb
    obtain ⟨s,hs,ha⟩ := mem_iUnion₂.mp ha
    obtain ⟨t,ht,hb⟩ := mem_iUnion₂.mp hb
    rcases lt_trichotomy s t with lt|same|gt
    · exact Or.inl (order _ _ lt _ ha _ hb)
    · subst t
      left
      intro i
      exact le_of_not_gt fun h => hs (mem_iUnion_of_mem i (show s ∈ J i from ⟨b i,⟨b,hb,rfl⟩,a i,⟨a,ha,rfl⟩,h⟩))
    · exact Or.inr (order _ _ gt _ hb _ ha)
  have ex : volume (⋃ t ∈ bad, decode '' G t) = 0 := (measure_biUnion_null_iff countable).mpr (fun t _ => null t)
  apply measure_mono_null _ (measure_union_null (null_ordered_separator_pairs C chain decode lip) ex)
  intro y hy
  obtain ⟨t,a,ha,rfl⟩ := mem_iUnion.mp hy
  by_cases h : t ∈ bad
  · exact Or.inr (mem_iUnion₂.mpr ⟨t,h,⟨a,ha,rfl⟩⟩)
  · exact Or.inl ⟨a,mem_iUnion₂.mpr ⟨t,h,ha⟩,rfl⟩

private abbrev ProbeIndex := Fin 2 × Fin 4
private def slopeCode (L : ℝ) (D : Fin 2 → ℝ) (t : ℝ) (p : Fin 2 → RuledSlope) (j : ProbeIndex) :=
  ![t,p j.1 (probe (-L)),p j.1 (probe L),p j.1 (ruling t)+D j.1*t] j.2

private def slopeDecode (L : ℝ) (D : Fin 2 → ℝ) (k : Fin 2) (a : ProbeIndex → ℝ) :=
  reconstructSlope L (a (k,0)) (a (k,1)) (a (k,2)) (a (k,3)-D k*a (k,0))

private theorem slopeDecode_lipschitz (L : ℝ) (D : Fin 2 → ℝ) (k : Fin 2) : LocallyLipschitz (slopeDecode L D k) := by
  apply ContDiff.locallyLipschitz (𝕂:=ℝ)
  change ContDiff ℝ 1 (fun a : ProbeIndex → ℝ =>
    (a (k,3) - D k * a (k,0) - a (k,0) * ((a (k,2) - a (k,1))/(2*L))) • (EuclideanSpace.projₗ (𝕜:=ℝ) (0 : Fin 3)).toContinuousLinearMap +
    ((a (k,1)+a (k,2))/2) • (EuclideanSpace.projₗ (𝕜:=ℝ) (1 : Fin 3)).toContinuousLinearMap +
    ((a (k,2)-a (k,1))/(2*L)) • (EuclideanSpace.projₗ (𝕜:=ℝ) (2 : Fin 3)).toContinuousLinearMap)
  simp only [div_eq_mul_inv]
  fun_prop

private theorem slopeDecode_code {L : ℝ} (hL : 0<L) (D : Fin 2 → ℝ) (t : ℝ) (p : Fin 2 → RuledSlope) (k : Fin 2) :
    slopeDecode L D k (slopeCode L D t p) = p k := by
  simp [slopeDecode,slopeCode,reconstruct_ruled_slope hL]

/-- Null slope values on the ruled piece, on subgradient fibers. The same slopes
support each convex function at both ends of the corresponding ruling.
The separator choice supplies the last (zero-width rectangle) property. -/
theorem null_ruled_slope_pairs (J : Set ℝ) {L : ℝ} (hL : 0<L) (Ω : Set (Space 3))
    (F : Fin 2 → Space 3 → ℝ) (K : Fin 2 → ℝ → Set RuledSlope) (D : Fin 2 → ℝ)
    (ends : ∀ t ∈ J, gridPoint (-L) t ∈ Ω ∧ gridPoint L t ∈ Ω)
    (shared : ∀ k t, t ∈ J → ∀ p ∈ K k t, p ∈ subgradOn Ω (F k) (gridPoint (-L) t) ∧ p ∈ subgradOn Ω (F k) (gridPoint L t))
    (controlled : ∀ k s, s ∈ J → ∀ t ∈ J, s<t → rulingSlope (F k) L s + D k*s ≤ rulingSlope (F k) L t + D k*t)
    (ξ : Fin 2 → RuledSlope → ℝ) (lip : ∀ k, LocallyLipschitz (ξ k))
    (flat : ∀ t ∈ J, (ξ 0 '' K 0 t).Subsingleton ∨ (ξ 1 '' K 1 t).Subsingleton) :
    volume (⋃ t ∈ J, (ξ 0 '' K 0 t) ×ˢ (ξ 1 '' K 1 t)) = 0 := by
  classical
  let G (t : ℝ) := {a | t ∈ J ∧ ∃ p : Fin 2 → RuledSlope, (∀ k, p k ∈ K k t) ∧ a=slopeCode L D t p}
  let decode (a : ProbeIndex → ℝ) := (ξ 0 (slopeDecode L D 0 a),ξ 1 (slopeDecode L D 1 a))
  have inv (t) (p) : decode (slopeCode L D t p) = (ξ 0 (p 0),ξ 1 (p 1)) := by simp [decode,slopeDecode_code hL]
  have ord : ∀ s t, s<t → ∀ a ∈ G s, ∀ b ∈ G t, a ≤ b := by
    rintro s t st _ ⟨hs,p,hp,rfl⟩ _ ⟨ht,q,hq,rfl⟩ ⟨k,i⟩
    have ps := shared k s hs (p k) (hp k)
    have qt := shared k t ht (q k) (hq k)
    have ep := ends s hs
    have eq := ends t ht
    fin_cases i
    · exact st.le
    · exact ordered_grid_probes st ep.1 eq.1 ps.1 qt.1
    · exact ordered_grid_probes st ep.2 eq.2 ps.2 qt.2
    · change p k (ruling s)+D k*s ≤ q k (ruling t)+D k*t
      rw [ruling_slope_eq hL ep.1 ep.2 ps.1 ps.2,ruling_slope_eq hL eq.1 eq.2 qt.1 qt.2]
      exact controlled k s hs t ht st
  let R (t) := (ξ 0 '' K 0 t) ×ˢ (ξ 1 '' K 1 t)
  have into (t : ℝ) : decode '' G t ⊆ R t := by
    rintro _ ⟨_,⟨_,p,hp,rfl⟩,rfl⟩
    rw [inv]
    exact ⟨⟨_,hp 0,rfl⟩,⟨_,hp 1,rfl⟩⟩
  have nul (t : ℝ) : volume (decode '' G t)=0 := by
    by_cases ht : t ∈ J
    · apply measure_mono_null (into t)
      change ((volume : Measure ℝ).prod volume) _=0
      rw [Measure.prod_prod]
      rcases flat t ht with e|e
      · rw [e.measure_zero volume,zero_mul]
      · rw [e.measure_zero volume,mul_zero]
    · have empty : G t = ∅ := eq_empty_iff_forall_notMem.mpr (fun _ h => ht h.1)
      simp [empty]
  have nullAll := null_ordered_decoded_fibres G ord decode
    (((lip 0).comp (slopeDecode_lipschitz L D 0)).prodMk ((lip 1).comp (slopeDecode_lipschitz L D 1))) nul
  apply measure_mono_null _ nullAll
  intro w hw
  obtain ⟨t,ht,⟨p,hp,pw⟩,q,hq,qw⟩ := mem_iUnion₂.mp hw
  let pair : Fin 2 → RuledSlope := ![p,q]
  have belongs (k : Fin 2) : pair k ∈ K k t := by fin_cases k; exact hp; exact hq
  apply mem_iUnion_of_mem t
  refine ⟨slopeCode L D t pair,⟨ht,pair,belongs,rfl⟩,?_⟩
  rw [inv]
  exact Prod.ext pw qw

end AFEquality.Parabolic
