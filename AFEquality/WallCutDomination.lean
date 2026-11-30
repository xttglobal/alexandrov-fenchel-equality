/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallCutVessel
import AFEquality.WallCutContact
import AFEquality.MixedWallHinge

/-! Domination of the complete wall cut, including the opposite boundary
ray of each corner, by each of the two vessels. -/

noncomputable section
namespace AFEquality.Extrusion.WallCut
open Set MeasureTheory MixedChartWindow WallLeaf
open scoped RealInnerProductSpace

/-- A quadratic test in any tangent direction compares the planar
cofactor to the f-vessel. The hypothesis on g is the kink at its base.
The contact equality is retained on all of F ∩ G, even at the corner. -/
theorem vessel_dominates (W : MixedChartWindow 3) (hit : (plane ⁻¹' W.region).Nonempty)
    (g u : W.Entry) (G : Kink W g) {F : Set (Space 2)} (mF : MeasurableSet F)
    {A : Set (Space 2)} (mA : MeasurableSet A) (inside : plane '' A ⊆ interior W.region)
    (v : Space 2) :
    ((G.k:ℝ)/6)*wallStress W hit u (F ∩ G.flat) v v A ≤ planarBlock (vessel W g u F) v v A := by
  let V := sectionWindow W hit
  let U := sectionEntry W hit u
  let E := A ∩ (F ∩ G.flat)
  have me : MeasurableSet E := mA.inter (mF.inter G.measurable_flat)
  have ae : E ⊆ A := inter_subset_left
  have ambient := (image_mono ae).trans inside
  have inc : E ⊆ interior V.region := (image_subset_iff.mp ambient).trans
    (interior_maximal (preimage_mono interior_subset) (isOpen_interior.preimage plane_embedding.continuous))
  have first : innerSL ℝ G.q ∈ subgradOn W.domain g.val (plane G.base) := by
    simpa using G.at_base (t:=0) ⟨le_rfl,G.k.coe_nonneg⟩
  have bound := closed_leaf_lower W V g u U G.q G.k (image_preimage_subset _ _) (fun _ _ => rfl)
    first (G.at_base (t:=(G.k:ℝ)) ⟨G.k.coe_nonneg,le_rfl⟩) me inc ambient
    (fun _ h => G.endpoint_support h.2.2) G.base_mem (plane v)
  simp only [projection,plane,drop_insertZero] at bound
  rw [planar_vessel_apply W g u mF v v mA]
  unfold wallStress
  rw [_root_.smul_apply,smul_eq_mul,VectorMeasure.restrict_apply _ (mF.inter G.measurable_flat) mA]
  change _ * (2 * V.mixedHessianTensor 0 (fun _ => U) v v E) ≤ _
  rw [show ((G.k:ℝ)/6)*(2*V.mixedHessianTensor 0 (fun _ => U) v v E) =
      ((G.k:ℝ)/3)*V.mixedHessianTensor 0 (fun _ => U) v v E by ring]
  apply bound.trans
  have mI := plane_embedding.measurableEmbedding.measurableSet_image.mpr (mA.inter mF)
  have mE := plane_embedding.measurableEmbedding.measurableSet_image.mpr me
  rw [W.mixedHessianTensor_diagonal,Measure.toSignedMeasure_apply_measurable mE,
    Measure.toSignedMeasure_apply_measurable mI]
  exact measureReal_mono (image_mono (show E ⊆ A ∩ F from fun _ h => ⟨h.1,h.2.1⟩))

/-- Both normal directions are controlled on the same Borel set, with the
positive kink of the opposite entry as the respective normalization. -/
theorem two_vessels_dominate (W : MixedChartWindow 3) (hit : (plane ⁻¹' W.region).Nonempty)
    (f g u : W.Entry) (F : Kink W f) (G : Kink W g)
    {A : Set (Space 2)} (mA : MeasurableSet A) (inside : plane '' A ⊆ interior W.region)
    (v w : Space 2) :
    ((G.k:ℝ)/6)*wallStress W hit u (F.flat ∩ G.flat) v v A ≤
        planarBlock (vessel W g u F.flat) v v A ∧
    ((F.k:ℝ)/6)*wallStress W hit u (F.flat ∩ G.flat) w w A ≤
        planarBlock (vessel W f u G.flat) w w A :=
  ⟨vessel_dominates W hit g u G F.measurable_flat mA inside v,
   by simpa only [inter_comm G.flat F.flat] using vessel_dominates W hit f u F G.measurable_flat mA inside w⟩

end AFEquality.Extrusion.WallCut
