/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BallDirections
import AFEquality.MixedVolume
import Mathlib.Topology.Separation.GDelta
import Mathlib.MeasureTheory.Measure.Support

/-! Borel sets of directions whose entire exposed face lies in a fixed patch.
The face normal cone also gives the exposed-direction form of the upper bound. -/
noncomputable section
namespace AFEquality
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {m n : ℕ}

def facePatch (K : Body n) (P : Set (Space n)) : Set (Sphere n) :=
  {u | exposedFace K u.val ⊆ P}

theorem isOpen_facePatch (K : Body n) {P : Set (Space n)} (hP : IsOpen P) :
    IsOpen (facePatch K P) := by
  let G : Set (Sphere n × Space n) :=
    (univ ×ˢ (K : Set _)) ∩
      ({z | ⟪z.1.val,z.2⟫ = h K z.1.val} ∩ Prod.snd ⁻¹' Pᶜ)
  have hG : IsCompact G :=
    (isCompact_univ.prod K.isCompact).inter_right
      ((isClosed_eq ((continuous_subtype_val.comp continuous_fst).inner continuous_snd)
        ((continuous_h K).comp (continuous_subtype_val.comp continuous_fst))).inter
        (hP.isClosed_compl.preimage continuous_snd))
  have he : (facePatch K P)ᶜ = Prod.fst '' G := by
    ext u
    constructor
    · intro hu
      change ¬ exposedFace K u.val ⊆ P at hu
      obtain ⟨x,hx,hout⟩ := not_subset.mp hu
      exact ⟨(u,x),⟨⟨mem_univ _,hx.1⟩,hx.2,hout⟩,rfl⟩
    · rintro ⟨⟨u,x⟩,hx,rfl⟩ hu
      exact hx.2.2 (hu ⟨hx.1.2,hx.2.1⟩)
  exact isClosed_compl_iff.mp (he ▸ (hG.image continuous_fst).isClosed)

theorem isGδ_facePatch (K : Body n) {P : Set (Space n)} (hP : IsClosed P) :
    IsGδ (facePatch K P) := by
  obtain ⟨U,hU,rfl⟩ := hP.isGδ.eq_iInter_nat
  have he : facePatch K (⋂ i, U i) = ⋂ i, facePatch K (U i) := by
    ext u
    simp only [facePatch,mem_setOf_eq,mem_iInter,subset_iInter_iff]
  rw [he]
  exact IsGδ.iInter_of_isOpen fun i => isOpen_facePatch K (hU i)

def exposedDirections (C : Fin m → Body n) : Set (Sphere n) :=
  {u | ∀ I : Finset (Fin m), I.Nonempty →
    I.card ≤ Module.finrank ℝ (Submodule.span ℝ (faceNormalCone (∑ i ∈ I, C i) u.val))ᗮ}

theorem exposedDirections_subset_extremeDirections (C : Fin m → Body n) :
    exposedDirections C ⊆ extremeDirections C := by
  intro u hu I hi
  exact (hu I hi).trans (Submodule.finrank_mono
    (Submodule.orthogonal_le (Submodule.span_mono (touchingCone_subset_normalCone _ _))))

/-- The null exceptional set can be an arbitrary measurable envelope of the
non-exposed directions. No measurability of exposedDirections itself is needed. -/
theorem upper_support_of_null_exception (C : Fin m → Body n) (μ : Measure (Sphere n))
    {N : Set (Sphere n)} (hN : μ N = 0) (covers : (exposedDirections C)ᶜ ⊆ N) :
    μ.support ⊆ closure (exposedDirections C) ∧
      closure (exposedDirections C) ⊆ closure (extremeDirections C) := by
  refine ⟨Measure.support_subset_of_isClosed isClosed_closure ?_,
    closure_mono (exposedDirections_subset_extremeDirections C)⟩
  exact measure_mono_null ((compl_subset_compl.mpr subset_closure).trans covers) hN

end AFEquality
