/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NullExtremeInteriorPencilTransferFibres
import AFEquality.ConjugateHessianDisintegrationLabels

/-! The rank-one fibre density in conjugate chord coordinates, with the label
measure and bending kernel of the transverse stress identity. -/

noncomputable section
namespace AFEquality.NullExtremeInterior.PencilTransfer
open Set Metric MeasureTheory Matrix Extrusion WallEdge
open scoped ENNReal NNReal
open ConjugateHessianDisintegration

/-- The transverse identities of the two Hessian expressions imply the leafwise
a.e. positive outer product for the pencil. -/
theorem physical_outer_of_tests {Ω : Set (Space 3)} {f : Space 3 → ℝ} {P : ChordPatch Ω f}
    (S : Source P) (τ : Measure (Space 3)) (v : Space 3 → Space 2) (bv : ∀ i, BoundedBorel (fun x => v x i))
    (R : Space 3 → ℝ) (ir : Integrable R τ) (k : S.Y → Measure ℝ) (mk : Measurable k)
    (bound : ∃ K : ℝ≥0, ∀ y, k y univ ≤ K)
    (tested : ∀ ζ, TestOn S.N ζ → ∀ i j : Fin 2,
      (∫ y : S.Y, ∫ s, ζ (chartPoint P.w y s)*(S.E₀ y i j+s*S.E₁ y i j)/6 ∂(k y)
        ∂S.β.comap (Subtype.val : S.Y → Space 2)) =
      ∫ x, ζ x*(R x*v x i*v x j) ∂τ) :
    ∀ᵐ y : S.Y ∂S.β.comap (Subtype.val : S.Y → Space 2), ∀ᵐ s ∂(k y).restrict S.I,
      ∃ r>0, ∀ i j, S.E₀ y i j+s*S.E₁ y i j=r*v (chartPoint P.w y s) i*v (chartPoint P.w y s) j := by
  let β := S.β.comap (Subtype.val : S.Y → Space 2)
  have mY : MeasurableSet S.Y := isOpen_ball.measurableSet
  have mp : MeasurePreserving (Subtype.val : S.Y → Space 2) β S.β := by
    refine ⟨measurable_subtype_coe,?_⟩
    change (S.β.comap (Subtype.val : S.Y → Space 2)).map
      (Subtype.val : S.Y → Space 2) = S.β
    rw [map_comap_subtype_coe mY,Measure.restrict_eq_self_of_ae_mem S.β_carried]
  let T (z : S.Y × ℝ) := chartPoint P.w z.1 z.2
  have mt : Measurable T := by
    have label : Measurable (fun z : S.Y × ℝ => (z.1 : Space 2)) :=
      measurable_subtype_coe.comp measurable_fst
    have height : Measurable (fun z : S.Y × ℝ => z.2) := measurable_snd
    have slope : Measurable (fun z : S.Y × ℝ => P.w z.1) :=
      (P.continuous_w S.base_inside).restrict.measurable.comp measurable_fst
    change Measurable ((fun u : Space 2 × ℝ => atHeight u.1 u.2) ∘
      (fun z : S.Y × ℝ => ((z.1 : Space 2) + z.2 • P.w z.1,z.2)))
    exact continuous_atHeight.measurable.comp ((label.fun_add (height.fun_smul slope)).prodMk height)
  have box (y : S.Y) (s : ℝ) : T (y,s)∈S.N ↔ s∈S.I := by
    constructor
    · rintro ⟨⟨b,t⟩,⟨_,ht⟩,h⟩
      have e := congrArg (fun z : Space 3 => z 2) h
      simp only [T,chartPoint,height_atHeight] at e
      exact e ▸ ht
    · exact fun hs => ⟨(y.val,s),⟨y.property,hs⟩,rfl⟩
  exact fibre_outer_of_tests β S.open_N S.radius T mt box (fun y => S.E₀ y) (fun y => S.E₁ y)
    (fun i j => (S.E₀_measurable i j).comp measurable_subtype_coe)
    (fun i j => (S.E₁_measurable i j).comp measurable_subtype_coe)
    (fun i j => mp.integrable_comp_of_integrable (S.E₀_integrable i j))
    (fun i j => mp.integrable_comp_of_integrable (S.E₁_integrable i j))
    (mp.quasiMeasurePreserving.tendsto_ae S.positive_pencil) τ v bv R ir k mk bound tested

end AFEquality.NullExtremeInterior.PencilTransfer
