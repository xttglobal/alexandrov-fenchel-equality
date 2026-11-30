/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallLeaf
import AFEquality.WallEdgeTensor
import AFEquality.WallLeafPlanar
import AFEquality.WallCutAtom

/-! The two ambient contact vessels and their restrictions in a chart
adapted to the plane of the wall. -/

noncomputable section
namespace AFEquality.Extrusion.WallCut
open Set MeasureTheory Filter MixedChartWindow WallLeaf
open scoped Topology ContDiff RealInnerProductSpace NNReal

abbrev Stress (n : ℕ) := Space n → Space n → SignedMeasure (Space n)

/-- A local proportionality of measures transports column divergence. -/
theorem divergence_of_local_multiple {n : ℕ} {S T : Stress n} {O D : Set (Space n)}
    (mo : MeasurableSet O) (inc : O ⊆ D) (div : ColumnDivergenceFree D S)
    (a : ℝ) (nz : a ≠ 0)
    (onO : ∀ v w, (S v w).restrict O = a • (T v w).restrict O) :
    ColumnDivergenceFree O T := by
  intro f hf cf supp b
  let e := @WallEdge.axis n
  have loc (j : Fin n) (μ : SignedMeasure (Space n)) :
      (∫ᵛ x in O, fderiv ℝ f x (e j) ∂•μ) = ∫ᵛ x, fderiv ℝ f x (e j) ∂•μ := by
    apply VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero mo
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (supp h))]
    rfl
  have term (j : Fin n) :
      (∫ᵛ x, fderiv ℝ f x (e j) ∂•(S (e j) (e b))) =
        a*(∫ᵛ x, fderiv ℝ f x (e j) ∂•(T (e j) (e b))) := by
    rw [← loc j (S _ _),← loc j (T _ _)]
    change (∫ᵛ x, fderiv ℝ f x (e j) ∂•((S _ _).restrict O)) = _
    rw [onO,VectorMeasure.integral_smul_vectorMeasure]; rfl
  have z := div f hf cf (supp.trans inc) b
  change (∑ j, ∫ᵛ x, fderiv ℝ f x (e j) ∂•(S (e j) (e b))) = 0 at z
  simp_rw [term,← Finset.mul_sum] at z
  exact (mul_eq_zero.mp z).resolve_left nz

/-- The planar stress is the cofactor of the distributional Hessian of
the restriction of u. The factor two is the planar normalization. -/
def wallStress (W : MixedChartWindow 3) (hit : (plane ⁻¹' W.region).Nonempty)
    (u : W.Entry) (L : Set (Space 2)) : Stress 2 := fun v w =>
  (2 : ℝ) • (((sectionWindow W hit).mixedHessianTensor 0 (fun _ => sectionEntry W hit u) v w).restrict L)

theorem wallStress_positive (W : MixedChartWindow 3) (hit : (plane ⁻¹' W.region).Nonempty)
    (u : W.Entry) {L A : Set (Space 2)} (mL : MeasurableSet L) (mA : MeasurableSet A)
    (v : Space 2) : 0 ≤ wallStress W hit u L v v A := by
  unfold wallStress
  rw [_root_.smul_apply,smul_eq_mul,VectorMeasure.restrict_apply _ mL mA]
  exact mul_nonneg (by norm_num) ((sectionWindow W hit).mixedHessianTensor_pos 0 _ v (mA.inter mL))

theorem wallStress_no_atom (W : MixedChartWindow 3) (hit : (plane ⁻¹' W.region).Nonempty)
    (u : W.Entry) {L : Set (Space 2)} (mL : MeasurableSet L) {c : Space 2}
    (inside : c ∈ interior (sectionWindow W hit).region) (v w : Space 2) :
    (wallStress W hit u L v w).restrict {c} = 0 := by
  rw [VectorMeasure.restrict_singleton]
  suffices zero : wallStress W hit u L v w {c} = 0 by simp [zero]
  unfold wallStress
  rw [_root_.smul_apply,smul_eq_mul,VectorMeasure.restrict_apply _ mL (measurableSet_singleton c)]
  by_cases h : c ∈ L
  · rw [inter_eq_left.mpr (singleton_subset_iff.mpr h),tensor_singleton _ _ _ inside,mul_zero]
  · simp [singleton_inter_eq_empty.mpr h]

/-- The f-vessel uses g and u as partners. Exchanging f and g constructs
the other vessel. The spatial cut is the closed flat, including its edge. -/
def vessel (W : MixedChartWindow 3) (g u : W.Entry) (F : Set (Space 2)) : Stress 3 :=
  cutTensor (fun v w => W.mixedHessianTensor 0 (Fin.cons g (fun _ => u)) v w) (plane '' F)

theorem vessel_carried (W : MixedChartWindow 3) (g u : W.Entry) {F : Set (Space 2)}
    (mF : MeasurableSet F) (v w : Space 3) :
    (vessel W g u F v w).restrict (range plane) = vessel W g u F v w := by
  unfold vessel cutTensor
  rw [VectorMeasure.restrict_restrict _ plane_embedding.isClosed_range.measurableSet
    (plane_embedding.measurableEmbedding.measurableSet_image.mpr mF),
    inter_eq_right.mpr (image_subset_range _ _)]

theorem vessel_positive (W : MixedChartWindow 3) (g u : W.Entry) {F : Set (Space 2)}
    (mF : MeasurableSet F) (v : Space 2) {A : Set (Space 2)} (mA : MeasurableSet A) :
    0 ≤ planarBlock (vessel W g u F) v v A := by
  unfold planarBlock vessel cutTensor
  have proj := projection.continuous_of_finiteDimensional.measurable
  rw [VectorMeasure.map_apply _ proj mA,VectorMeasure.restrict_apply _
    (plane_embedding.measurableEmbedding.measurableSet_image.mpr mF) (mA.preimage proj)]
  exact W.mixedHessianTensor_pos 0 _ _ ((mA.preimage proj).inter
    (plane_embedding.measurableEmbedding.measurableSet_image.mpr mF))

theorem planar_vessel_apply (W : MixedChartWindow 3) (g u : W.Entry) {F : Set (Space 2)}
    (mF : MeasurableSet F) (v w : Space 2) {A : Set (Space 2)} (mA : MeasurableSet A) :
    planarBlock (vessel W g u F) v w A =
      W.mixedHessianTensor 0 (Fin.cons g (fun _ => u)) (plane v) (plane w) (plane '' (A ∩ F)) := by
  unfold planarBlock vessel cutTensor
  have proj := projection.continuous_of_finiteDimensional.measurable
  rw [VectorMeasure.map_apply _ proj mA,VectorMeasure.restrict_apply _
    (plane_embedding.measurableEmbedding.measurableSet_image.mpr mF) (mA.preimage proj)]
  congr 1
  ext z
  constructor
  · rintro ⟨ha,⟨x,hx,rfl⟩⟩
    exact ⟨x,⟨by simpa [projection,plane,drop_insertZero] using ha,hx⟩,rfl⟩
  · rintro ⟨x,⟨ha,hx⟩,rfl⟩
    exact ⟨by simpa [projection,plane,drop_insertZero] using ha,⟨x,hx,rfl⟩⟩

/-- On an open patch of the other leaf, the entire vessel equals the wall
stress times k/6, including every Borel subset of the first flat's edge. -/
theorem vessel_on_leaf (W : MixedChartWindow 3) (hit : (plane ⁻¹' W.region).Nonempty)
    (g u : W.Entry) (q : Space 3) (k : ℝ≥0)
    {F G P : Set (Space 2)} (mF : MeasurableSet F) (mG : MeasurableSet G) (mP : MeasurableSet P)
    (sub : P ⊆ G) (inside : plane '' P ⊆ interior W.region)
    (kink : ∀ x ∈ P, {p | innerSL ℝ p ∈ subgradOn W.domain g.val (plane x)} =
      (fun t : ℝ => q+t • normal) '' Icc 0 (k:ℝ)) (v w : Space 2) :
    (planarBlock (vessel W g u F) v w).restrict P =
      ((k:ℝ)/6) • (wallStress W hit u (F ∩ G) v w).restrict P := by
  let V := sectionWindow W hit
  let U := sectionEntry W hit u
  ext A mA
  let E := (A ∩ P) ∩ F
  have me : MeasurableSet E := (mA.inter mP).inter mF
  have ep : E ⊆ P := inter_subset_left.trans inter_subset_right
  have reg : P ⊆ interior V.region := (image_subset_iff.mp inside).trans
    (interior_maximal (preimage_mono interior_subset) (isOpen_interior.preimage plane_embedding.continuous))
  have leaf := one_leaf_tensor W V g u U q k (image_preimage_subset _ _) (fun _ _ => rfl)
    me (ep.trans reg) ((image_mono ep).trans inside) (fun x hx => kink x (ep hx)) (plane v) (plane w)
  have eq : (A ∩ P) ∩ (F ∩ G) = E := by
    ext x; exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,⟨h.2,sub h.1.2⟩⟩⟩
  rw [VectorMeasure.restrict_apply _ mP mA,planar_vessel_apply W g u mF v w (mA.inter mP)]
  simp only [wallStress,_root_.smul_apply,smul_eq_mul,VectorMeasure.restrict_apply _ mP mA,
    VectorMeasure.restrict_apply _ (mF.inter mG) (mA.inter mP),eq]
  simp only [projection,plane,drop_insertZero] at leaf
  change _ = _ * (2 * V.mixedHessianTensor 0 (fun _ => U) v w E)
  rw [leaf]; ring

theorem divergence_on_leaf (W : MixedChartWindow 3) (hit : (plane ⁻¹' W.region).Nonempty)
    (g u : W.Entry) (q : Space 3) {k : ℝ≥0} (pos : 0 < k)
    {F G P : Set (Space 2)} (mF : MeasurableSet F) (mG : MeasurableSet G) (op : IsOpen P)
    (sub : P ⊆ G) {D : Set (Space 3)} (od : IsOpen D) (pd : plane '' P ⊆ D)
    (inside : D ⊆ interior W.region)
    (kink : ∀ x ∈ P, {p | innerSL ℝ p ∈ subgradOn W.domain g.val (plane x)} =
      (fun t : ℝ => q+t • normal) '' Icc 0 (k:ℝ))
    (div : ColumnDivergenceFree D (vessel W g u F)) :
    ColumnDivergenceFree P (wallStress W hit u (F ∩ G)) := by
  apply divergence_of_local_multiple op.measurableSet (image_subset_iff.mp pd)
    (planar_divergence od _ (fun _ _ => vessel_carried W g u mF _ _) div) ((k:ℝ)/6)
    (div_ne_zero (NNReal.coe_ne_zero.mpr pos.ne') (by norm_num))
  exact vessel_on_leaf W hit g u q k mF mG op.measurableSet sub (pd.trans inside) kink

end AFEquality.Extrusion.WallCut
