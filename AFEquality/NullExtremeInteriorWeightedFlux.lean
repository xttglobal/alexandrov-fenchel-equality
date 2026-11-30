/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NullExtremeInteriorContact
import AFEquality.SheetContactVessel
import AFEquality.CompactSlopeCut
import AFEquality.ScalarDensityIntegral

/-! Compact slope cuts give the divergence identity after multiplication
by arbitrary bounded Borel functions of the chord label. -/

noncomputable section
namespace AFEquality.NullExtremeInterior
open Set MeasureTheory Extrusion Parabolic
open Extrusion.MixedChartWindow
open scoped ENNReal

private theorem signed_zero_of_closed {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    (ν : SignedMeasure X) (h : ∀ K : Set X, IsClosed K → ν K=0) : ν=0 := by
  let J := ν.toJordanDecomposition
  have eq (K : Set X) (ck : IsClosed K) : J.posPart K=J.negPart K := by
    have zero := h K ck
    rw [← ν.toSignedMeasure_toJordanDecomposition,JordanDecomposition.toSignedMeasure,
      _root_.sub_apply,Measure.toSignedMeasure_apply_measurable ck.measurableSet,
      Measure.toSignedMeasure_apply_measurable ck.measurableSet,sub_eq_zero] at zero
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp zero
  have same : J.posPart=J.negPart := ext_of_generate_finite _
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed eq (eq univ isClosed_univ)
  rw [← ν.toSignedMeasure_toJordanDecomposition]
  change J.posPart.toSignedMeasure-J.negPart.toSignedMeasure=0
  ext A ma
  rw [_root_.sub_apply,Measure.toSignedMeasure_apply_measurable ma,Measure.toSignedMeasure_apply_measurable ma,same,sub_self]
  rfl

/-- Vanishing on the preimage of every closed label set suffices for all
bounded Borel label weights. -/
theorem weighted_zero_of_label_cuts {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace Y] [BorelSpace Y] (μ : Measure X) [IsFiniteMeasure μ] (π : X → Y) (mπ : Measurable π)
    (F : X → ℝ) (hF : BoundedBorel F) (cut : ∀ A : Set Y, IsClosed A → ∫ x in π ⁻¹' A, F x ∂μ = 0)
    (g : Y → ℝ) (hg : BoundedBorel g) : (∫ x, g (π x)*F x ∂μ)=0 := by
  let ν := μ.withDensityᵥ F
  haveI : IsFiniteMeasure ν.variation := signed_variation_finite ν
  have zero : ν.map π=0 := by
    apply signed_zero_of_closed
    intro A ca
    rw [VectorMeasure.map_apply ν mπ ca.measurableSet]
    exact (withDensityᵥ_apply (hF.integrable μ) (mπ ca.measurableSet)).trans (cut A ca)
  have hcomp : BoundedBorel (g ∘ π) := ⟨hg.1.comp mπ,hg.2.imp fun _ h x => h (π x)⟩
  change (∫ x, (g ∘ π) x*F x ∂μ)=0
  rw [← scalar_density_positive μ F (g ∘ π) hF hcomp]
  change (∫ᵛ x, g (π x) ∂•ν)=0
  rw [← VectorMeasure.integral_map mπ hg.1.aestronglyMeasurable (hcomp.signedIntegrable ν),zero]
  simp

namespace ChordPatch
variable {Ω : Set (Space 3)} {f : Space 3 → ℝ} (P : ChordPatch Ω f)

def measurableLabel : Space 3 → Space 2 := P.O.indicator P.label

theorem measurable_label : Measurable P.measurableLabel := by
  apply measurable_of_restrict_of_restrict_compl P.openSet.measurableSet
  · simpa only [measurableLabel,restrict_def,indicator_of_mem,Subtype.coe_prop] using
      (P.continuous_label.restrict).measurable
  · have h : P.Oᶜ.restrict P.measurableLabel = fun _ => 0 := funext fun x => indicator_of_notMem x.property _
    rw [h]; exact measurable_const

theorem contact_label (op : IsOpen Ω) (cv : ConvexOn ℝ Ω f) {K : Set (Space 2)}
    (base : ∀ y∈K, atHeight y 0 ∈ P.O) {x : Space 3} (hx : x∈P.O) :
    x ∈ contactVessel Ω ((fun y => atHeight y 0) '' K) f ↔ P.label x ∈ K := by
  constructor
  · rintro ⟨_,p,px,z,⟨y,hy,rfl⟩,py⟩
    have eq := P.label_eq_of_contact cv (base y hy) hx py px
    rw [eq]; simpa only [label,project,horizontal_atHeight,height_atHeight,zero_smul,sub_zero] using hy
  · intro hk
    let b := atHeight (P.label x) 0
    have hb : b∈P.O := base _ hk
    have xr : x∈gapRuling Ω f b := by
      have h := P.forward_line hb (x 2)
      rwa [P.chartPoint_label hx hb] at h
    obtain ⟨p,hp⟩ := subgradOn_nonempty op cv (P.inside hx)
    exact ⟨P.inside hx,p,hp,b,⟨P.label x,hk,rfl⟩,(P.subgrad b hb x hx xr) ▸ hp⟩

end ChordPatch

theorem chord_weighted_rowFlux (W : MixedChartWindow 3) (i : Fin 4) (B : Fin 2 → W.Entry) (f : W.Entry)
    (P : ChordPatch W.domain f.val) (D : Set (Space 3)) (od : IsOpen D) (inside : D ⊆ interior W.region)
    (zero : W.mass i (Fin.cons f B) D=0) (ζ : Space 3 → ℝ) (smooth : ContDiff ℝ 1 ζ)
    (compact : HasCompactSupport ζ) (supp : tsupport ζ ⊆ D) (patch : tsupport ζ ⊆ P.O)
    (base : ∀ x ∈ tsupport ζ, atHeight (P.label x) 0 ∈ P.O)
    (j : Fin 3) (g : Space 2 → ℝ) (hg : BoundedBorel g) :
    (∫ x, g (P.measurableLabel x)*W.rowFlux i B ζ j x ∂W.traceMass i B)=0 := by
  let F := W.rowFlux i B ζ j
  let τ := W.traceMass i B
  apply weighted_zero_of_label_cuts τ _ P.measurable_label F (W.rowFlux_bounded i B smooth compact j) _ g hg
  intro A ca
  let K := P.label '' tsupport ζ ∩ A
  have ck : IsCompact K := (compact.image_of_continuousOn (P.continuous_label.mono patch)).inter_right ca
  have core (y : Space 2) (hy : y ∈ K) : atHeight y 0 ∈ P.O := by obtain ⟨x,hx,rfl⟩ := hy.1; exact base x hx
  let C := (fun y => atHeight y 0) '' K
  have cont : Continuous fun y : Space 2 => atHeight y 0 := continuous_atHeight.comp (continuous_id.prodMk continuous_const)
  have cc : IsCompact C := ck.image cont
  have cΩ : C ⊆ W.domain := by rintro _ ⟨y,hy,rfl⟩; exact P.inside (core _ hy)
  let S := subgradientImage W.domain C f.val
  let V := slopeHit W.domain f.val S
  have cs : IsCompact S := compact_core_slopes W.isOpen f.property cc cΩ
  have cut := W.compact_slope_cut_divergence i B f od inside zero S cs ζ smooth compact supp j
  have mv : MeasurableSet V := measurable_slopeHit W.isOpen f.property cs
  have vanish : (∫ x in V, F x ∂τ)=0 := (W.cut_column_trace i B mv ζ smooth compact j).symm.trans cut
  have eq (x : Space 3) (hx : x ∈ tsupport ζ) : x ∈ P.measurableLabel ⁻¹' A ↔ x ∈ V := by
    rw [show x∈V ↔ P.label x∈K from P.contact_label W.isOpen f.property core (patch hx)]
    change P.O.indicator P.label x ∈ A ↔ _ ∧ _
    rw [indicator_of_mem (patch hx)]
    exact ⟨fun h => ⟨⟨x,hx,rfl⟩,h⟩,And.right⟩
  rw [← integral_indicator (P.measurable_label ca.measurableSet)]
  rw [← integral_indicator mv] at vanish
  apply Eq.trans _ vanish
  apply integral_congr_ae
  apply ae_of_all
  intro x
  by_cases hx : x∈tsupport ζ
  · by_cases h : x ∈ V
    · rw [indicator_of_mem h,indicator_of_mem ((eq x hx).mpr h)]
    · rw [indicator_of_notMem h,indicator_of_notMem (fun hh => h ((eq x hx).mp hh))]
  · have zz : F x=0 := W.rowFlux_zero_off i B hx j
    change (P.measurableLabel ⁻¹' A).indicator F x=V.indicator F x
    have van (E : Set (Space 3)) : E.indicator F x=0 := by
      by_cases h : x∈E
      · rw [indicator_of_mem h,zz]
      · exact indicator_of_notMem h _
    rw [van,van]

end AFEquality.NullExtremeInterior
