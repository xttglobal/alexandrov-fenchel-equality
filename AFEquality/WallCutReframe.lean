/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallCutFrame
import AFEquality.WallCutCofactor
import AFEquality.WallCutSeam

/-! Both the cofactor and the open leaf on a shared boundary are expressed
in the same orthonormal edge frame. -/

noncomputable section
namespace AFEquality.Extrusion.WallCut
open Set MeasureTheory WallLeaf MixedChartWindow WallEdge

def cutCofactor (V : MixedChartWindow 2) (U : V.Entry) (L : Set (Space 2)) : BilinearStress 2 :=
  (2:ℝ) • (V.mixedHessianTensor 0 (fun _ => U)).compr₂ (VectorMeasure.restrictₗ L)

theorem rotated_cofactor (V : MixedChartWindow 2) (U : V.Entry) {L : Set (Space 2)}
    (mL : MeasurableSet L) (e : Space 2 ≃ᵃⁱ[ℝ] Space 2) (v w : Space 2) :
    rotateStress e (cutCofactor V U L) v w =
      cutCofactor (frameWindow V e) (frameEntry V e U) (e ⁻¹' L) v w := by
  ext A mA
  have mEA : MeasurableSet (e '' A) := e.toHomeomorph.measurableEmbedding.measurableSet_image.mpr mA
  have mpre : MeasurableSet (e ⁻¹' L) := mL.preimage e.continuous.measurable
  rw [rotated_apply _ _ _ _ mA]
  change ((2:ℝ) • ((V.mixedHessianTensor 0 (fun _ => U) _ _).restrict L)) _ =
    ((2:ℝ) • (((frameWindow V e).mixedHessianTensor 0 (fun _ => frameEntry V e U) _ _).restrict _)) _
  rw [_root_.smul_apply,_root_.smul_apply,VectorMeasure.restrict_apply _ mL mEA,
    VectorMeasure.restrict_apply _ mpre mA,← Set.image_inter_preimage]
  exact congrArg (fun z : ℝ => (2:ℝ) • z) (tensor_frame V e 0 0 (fun _ => U) v w (mA.inter mpre))

/-- A zero exterior half-plane and the leaf identity on the open
interior half-plane give both input measures for the common-chord tests. -/
theorem common_chord_measures (W : MixedChartWindow 3) (hit : (plane ⁻¹' W.region).Nonempty)
    (g u : W.Entry) (q : Space 3) (k : NNReal) {F : Set (Space 2)} (mF : MeasurableSet F)
    {c n : Space 2} (unit : ‖n‖=1) (side : ∀ z ∈ F, inner ℝ n z ≤ inner ℝ n c)
    {O : Set (Space 2)} (mo : MeasurableSet O)
    (inside : plane '' (chordFrame c n '' O) ⊆ interior W.region)
    (fill : ∀ x ∈ O ∩ upper, chordFrame c n x ∈ F)
    (kink : ∀ x ∈ O ∩ upper, {p | innerSL ℝ p ∈ subgradOn W.domain g.val (plane (chordFrame c n x))} =
       (fun t : ℝ => q+t • normal) '' Icc 0 (k:ℝ)) :
    let e := chordFrame c n
    let V := sectionWindow W hit
    let H := planarHessian (frameWindow V e) 0 (frameEntry V e (sectionEntry W hit u))
    let S := rotateStress e (planarVessel W g u F)
    (∀ j : Fin 2, ((S (axis j) (axis 1)).restrict lower).restrict O = 0) ∧
    ∀ j : Fin 2, ((S (axis j) (axis 1)).restrict upper).restrict O =
      ((k:ℝ)/6) • (((cofactor H) 1 j).restrict upper).restrict O := by
  intro e V H S
  let U := sectionEntry W hit u
  let l := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let closedUpper := {x : Space 2 | 0 ≤ x 1}
  have mc : MeasurableSet closedUpper := measurableSet_le measurable_const l.continuous.measurable
  have mu : MeasurableSet upper := measurableSet_lt measurable_const l.continuous.measurable
  have ml : MeasurableSet lower := measurableSet_lt l.continuous.measurable measurable_const
  refine ⟨fun j => ?_,fun j => ?_⟩
  · have carried := planarVessel_carried_in_frame W g u mF unit side (axis j) (axis 1)
    change (S _ _).restrict closedUpper = _ at carried
    have empty : lower ∩ closedUpper = ∅ := eq_empty_iff_forall_notMem.mpr fun x h => (show x 1 < 0 from h.1).not_ge h.2
    rw [← carried,VectorMeasure.restrict_restrict _ ml mc,empty]
    simp
  · ext A mA
    let B := (A ∩ O) ∩ upper
    have mB : MeasurableSet B := (mA.inter mo).inter mu
    have mE : MeasurableSet (e '' B) := e.toHomeomorph.measurableEmbedding.measurableSet_image.mpr mB
    have subset : B ⊆ O ∩ upper := fun _ h => ⟨h.1.2,h.2⟩
    have ef : e '' B ⊆ F := image_subset_iff.mpr (fun x hx => fill x (subset hx))
    have within : plane '' (e '' B) ⊆ interior W.region :=
      (image_mono (image_mono (subset.trans inter_subset_left))).trans inside
    have reg : e '' B ⊆ interior V.region := (image_subset_iff.mp within).trans
      (interior_maximal (preimage_mono interior_subset) (isOpen_interior.preimage plane_embedding.continuous))
    have leaf := one_leaf_tensor W V g u U q k (image_preimage_subset _ _) (fun _ _ => rfl) mE reg within
      (fun _ ⟨x,hx,eq⟩ => eq ▸ kink x (subset hx)) (plane (e.linearIsometryEquiv (axis j)))
      (plane (e.linearIsometryEquiv (axis 1)))
    simp only [projection,plane,drop_insertZero] at leaf
    rw [VectorMeasure.restrict_apply _ mo mA,VectorMeasure.restrict_apply _ mu (mA.inter mo)]
    rw [show S (axis j) (axis 1) B = _ from planarVessel_rotated_apply W g u mF e (axis j) (axis 1) mB,
      inter_eq_left.mpr ef,leaf,tensor_frame V e 0 0 (fun _ => U) _ _ mB]
    change _ = (((k:ℝ)/6) • (((cofactor (planarHessian _ _ _)) 1 j).restrict upper).restrict O) A
    rw [_root_.smul_apply,VectorMeasure.restrict_apply _ mo mA,VectorMeasure.restrict_apply _ mu (mA.inter mo),
      cofactor_planarHessian]
    change ((k:ℝ)/3)*(frameWindow V e).mixedHessianTensor 0 (fun _ => frameEntry V e U) (axis j) (axis 1) B =
      ((k:ℝ)/6)*(2*(frameWindow V e).mixedHessianTensor 0 (fun _ => frameEntry V e U) (axis 1) (axis j) B)
    rw [(frameWindow V e).mixedHessianTensor_symm 0 _ (axis j) (axis 1)]; ring

end AFEquality.Extrusion.WallCut
