/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallPointContacts
import AFEquality.WallCutFrame
import AFEquality.MixedWallContact

/-! Transport the singleton-cut divergence from the ambient
coordinates to the disc on which the compact wall is measured. -/

noncomputable section
namespace AFEquality.Parabolic
open Set MeasureTheory Extrusion Extrusion.WallLeaf Extrusion.WallCut Extrusion.MixedChartWindow

theorem framed_vessel_divergence (W : MixedChartWindow 3) (e : Space 3 ≃ᵃⁱ[ℝ] Space 3)
    (f g u : W.Entry) (F : Kink (frameWindow W e) (frameEntry W e f))
    (p : Space 3 →L[ℝ] ℝ)
    (cut : contactSet (frameWindow W e).domain (frameEntry W e f).val F.mid =
      e ⁻¹' contactSet W.domain f.val p)
    {D : Set (Space 3)} (div : ColumnDivergenceFree D
      (cutTensor (fun v w => W.mixedHessianTensor 0 (Fin.cons g (fun _ => u)) v w)
        (slopeHit W.domain f.val {p}))) :
    ColumnDivergenceFree (e ⁻¹' D)
      (vessel (frameWindow W e) (frameEntry W e g) (frameEntry W e u) F.flat) := by
  let C := contactSet W.domain f.val p
  let B : Fin 2 → W.Entry := Fin.cons g (fun _ : Fin 1 => u)
  let T := (W.mixedHessianTensor 0 B).compr₂ (VectorMeasure.restrictₗ C)
  have eq : plane '' F.flat=e ⁻¹' C := F.image_flat.trans cut
  have me : MeasurableSet (plane '' F.flat) := plane_embedding.measurableEmbedding.measurableSet_image.mpr F.measurable_flat
  have mc : MeasurableSet C := e.toHomeomorph.toMeasurableEquiv.measurableSet_preimage.mp (eq ▸ me)
  rw [singleton_slope_cut] at div
  have df := divergence_frame e T div
  have tuple : frameEntry W e ∘ B = Fin.cons (frameEntry W e g) (fun _ : Fin 1 => frameEntry W e u) := by
    funext j; exact Fin.cases rfl (fun _ => rfl) j
  suffices frameTensor e T=vessel (frameWindow W e) (frameEntry W e g) (frameEntry W e u) F.flat by
    rwa [← this]
  funext v w
  ext A ma
  have mapA : MeasurableSet (e '' A) := e.toHomeomorph.measurableEmbedding.measurableSet_image.mpr ma
  have val := tensor_frame W e 0 0 B v w (ma.inter me)
  rw [tuple,Set.image_inter e.injective,eq,e.surjective.image_preimage] at val
  change ((W.mixedHessianTensor 0 B _ _).restrict C).map e.symm A =
    (((frameWindow W e).mixedHessianTensor 0 _ v w).restrict (plane '' F.flat)) A
  have imageEq : e.symm ⁻¹' A=e '' A := (e.toHomeomorph.image_eq_preimage_symm A).symm
  rw [VectorMeasure.map_apply _ e.symm.continuous.measurable ma,imageEq,
    VectorMeasure.restrict_apply _ mc mapA,VectorMeasure.restrict_apply _ me ma]
  simpa only [eq] using val

end AFEquality.Parabolic
