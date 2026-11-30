/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NullExtremeInteriorReduction
import AFEquality.NullExtremeInteriorLeaf
import AFEquality.NullExtremeInteriorTransverseStress
import AFEquality.NullExtremeInteriorPencilTransferPhysical
import AFEquality.PolarPairAnnihilationPhysical
import AFEquality.PhysicalHessianExists

/-! # Empty interior of the original extreme set

Assume an open subset of a null ball consists of extreme points.
`exists_commonPatch` chooses an original entry whose ruling differs
throughout a smaller ball from both partners. Write its chords as
`X(y,s) = (y + s w(y), s)`, and write the rulings of the first partner
in the same height coordinates.

* `pair_density_on_chords` applies compact subgradient cuts to the null
  triple. It gives the density of the pair formed by the distinguished
  entry and the second partner as a scalar times the outer product of
  the first partner's spatial direction with itself.
* `physical_transverse_pair` computes the transverse block of this same
  stress as the affine pencil `E₀(y) + s E₁(y)` against the bending
  measure of the second partner on the distinguished chord.
* `physical_outer_of_tests` identifies that pencil with a positive
  multiple of the projected first partner's outer product almost
  everywhere along almost every chord. The label measure is nonzero.
* On such a chord, `chord_bending_pos_of_extension` gives positive
  bending on each open subinterval. The second partner would otherwise
  have the distinguished direction in its flat somewhere. The kernel
  of the positive semidefinite pencil is constant on the open interval,
  so `leaf_directions_on_one_plane` puts the first partner's rulings in
  a single plane along the chord.
* `coincidence_of_partner_plane` forces equality with the second
  partner's ruling at the chord center, where the two are distinct.

The two partner rulings can coincide with each other. The argument
allows singular bending, trace and label measures. -/

noncomputable section
namespace AFEquality.NullExtremeInterior
open Set Metric MeasureTheory Parabolic RuledQuadric Extrusion WallEdge
open Extrusion.MixedChartWindow ConjugateHessianDisintegration

theorem CommonPatch.impossible {Ω F a R} {S : GapNullBall Ω F a R} {σ : Equiv.Perm (Fin 3)}
    (C : CommonPatch S σ) : False := by
  let W := ballWindow S
  let f := ballEntry S (σ 0)
  let g := ballEntry S (σ 2)
  let B := CommonPatch.pairEntries (S:=S) (σ:=σ)
  let τ := W.traceMass 0 B
  let density := W.hessianCoefficientDensity 0 B 2 2
  have inside : C.P.O⊆interior W.region := C.inBall.trans (interior_maximal ball_subset_closedBall isOpen_ball)
  obtain ⟨H,hh⟩ := W.exists_hessianOn 0 f inside
  obtain ⟨D⟩ := exists_source C.P S.open_domain (S.convex (σ 0))
  obtain ⟨pos,k,mk,bound,bend,tests⟩ := PolarPair.physical_transverse_pair W 0 f g D H hh (D.N_inside.trans inside)
  obtain ⟨L,bd⟩ := C.vector_bounded
  have bounded (j : Fin 2) : BoundedBorel (fun x => C.partnerVector x j) :=
    ⟨(PiLp.continuous_apply 2 _ j).measurable.comp C.vector_measurable,L,fun x =>
      (PiLp.norm_apply_le (C.partnerVector x) j).trans (bd x)⟩
  have step := PencilTransfer.physical_outer_of_tests D τ C.partnerVector bounded density
    (SignedMeasure.integrable_rnDeriv _ _) k mk bound (fun ζ t i j =>
      (tests ζ t i j).symm.trans (C.transverse_stress ⟨t.1,t.2.1,t.2.2.trans D.N_inside⟩ i j))
  let β := D.β.comap (Subtype.val : D.Y → Space 2)
  haveI : (ae β).NeBot := ae_neBot.mpr pos
  have mp := PolarPair.subtype_labels_preserving (show MeasurableSet D.Y from isOpen_ball.measurableSet) D.β_carried
  have psd : ∀ᵐ y : D.Y ∂β, ∀ s∈D.I, (D.E₀ y + s • D.E₁ y).PosSemidef ∧
      0 < (D.E₀ y + s • D.E₁ y).trace := mp.quasiMeasurePreserving.tendsto_ae D.positive_pencil
  obtain ⟨y,hy,rep⟩ := (psd.and step).exists
  exact C.excludes_leaf (D.base_inside y y.property) D.pos
    (fun s hs => D.fit _ y.property s (Ioo_subset_Icc_self hs)) (k y) (bend y).2
    (D.E₀ y) (D.E₁ y) (fun s hs => (hy s hs).1) rep

end AFEquality.NullExtremeInterior

namespace AFEquality.Parabolic
open Set Metric RuledQuadric

/-- The extreme set of a null ball has empty interior, in the original coordinates. -/
theorem GapNullBall.extreme_interior_empty {Ω F a R} (S : GapNullBall Ω F a R) :
    interior ({x | extremeOn Ω F x} ∩ ball a R)=∅ :=
  NullExtremeInterior.empty_interior_of_no_common_patch (fun C => C.impossible) S

theorem GapNullBall.extreme_interior_empty_on {Ω F a R} (S : GapNullBall Ω F a R)
    {U : Set (Space 3)} (inside : U ⊆ ball a R) : interior ({x | extremeOn Ω F x} ∩ U)=∅ := by
  apply subset_empty_iff.mp
  rw [←S.extreme_interior_empty]
  exact interior_mono (inter_subset_inter_right _ inside)

end AFEquality.Parabolic
