/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PlaneFluxMoment
import AFEquality.PlaneFluxSlopes
import AFEquality.MixedWallHinge
import AFEquality.WallLeaf

/-! The positive-part hinge is affine on the one-sided vessel.
Integration by parts identifies its vanishing mixed mass with the
sectional mixed measure of the two arbitrary convex partners. -/

noncomputable section
namespace AFEquality.Extrusion.PlaneFlux
open Set Metric MeasureTheory MixedChartWindow WallLeaf
open scoped Topology RealInnerProductSpace NNReal

theorem hinge_mass_zero (W : MixedChartWindow 3) (i : Fin 4) (B : Fin 2 → W.Entry)
    (φ g : W.Entry) {D U : Set (Space 3)} (od : IsOpen D) (inside : D ⊆ interior W.region)
    (zero : W.mass i (Fin.cons φ B) D=0) (ou : IsOpen U) (bu : Bornology.IsBounded U)
    (cu : Convex ℝ U) (sub : U ⊆ D) (L : Space 3 →L[ℝ] ℝ) (h : ℝ)
    (hg : ∀ x ∈ U, g.val x=max 0 (L x-h))
    (tangent : ∀ z ∈ U, L z=h → ∀ d ∈ flatDirectionsOn W.domain φ.val z, L d=0) :
    W.mass i (Fin.cons g B) U = 0 := by
  let E := Parabolic.contactVessel W.domain (U ∩ {z | h < L z}) φ.val
  let T := cutTensor (fun v w => W.mixedHessianTensor i B v w) E
  obtain ⟨ms,div,fill,away⟩ := one_sided_vessel W i B φ od inside zero ou bu cu sub L h tangent
  let μ := W.mass i (Fin.cons g B)
  have sym (v w) : T v w=T w v := congrArg (fun s : SignedMeasure (Space 3) => s.restrict E)
    (W.mixedHessianTensor_symm i B v w)
  have patch := restrict_zero_of_tests μ.toSignedMeasure ou (by
    intro ζ cf hf supp
    rw [scalar_signed_integral]
    rw [W.mixed_monge_ampere_integration_by_parts i B g ζ (cf.of_le (by decide)) hf (supp.trans (sub.trans inside))]
    have moment := affine_moment T sym div L (-h) ζ (cf.of_le (by decide)) hf (supp.trans sub)
    refine Eq.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_) moment
    change (∫ᵛ x, g.val x*component (actualHessian ζ) a b x ∂•(W.coefficient i B a b)) =
      ∫ᵛ x in E, (L x+ -h)*component (actualHessian ζ) a b x ∂•(W.coefficient i B a b)
    rw [← VectorMeasure.integral_indicator ms]
    congr 1
    funext x
    by_cases xu : x ∈ U
    · rw [hg x xu]
      rcases lt_trichotomy (L x) h with neg | eq | pos
      · rw [indicator_of_notMem (away x xu neg),max_eq_left (sub_nonpos.mpr neg.le),zero_mul]
      · by_cases mem : x ∈ E
        · rw [indicator_of_mem mem]; simp [eq]
        · rw [indicator_of_notMem mem]; simp [eq]
      · rw [indicator_of_mem (fill ⟨xu,pos⟩),max_eq_right (sub_nonneg.mpr pos.le),sub_eq_add_neg]
    · have outside : x ∉ tsupport (fderiv ℝ ζ) := fun hx => xu (supp (tsupport_fderiv_subset ℝ hx))
      have hz : actualHessian ζ x=0 := fderiv_of_notMem_tsupport ℝ outside
      by_cases mem : x ∈ E
      · rw [indicator_of_mem mem]; simp [component,hz]
      · rw [indicator_of_notMem mem]; simp [component,hz])
  have v := congrArg (fun s : SignedMeasure (Space 3) => s U) patch
  rw [VectorMeasure.restrict_apply _ ou.measurableSet ou.measurableSet,inter_self,
    Measure.toSignedMeasure_apply_measurable ou.measurableSet] at v
  exact (measureReal_eq_zero_iff (measure_ne_top μ U)).mp v

theorem section_mass_zero (W : MixedChartWindow 3) (B : Fin 2 → W.Entry) (φ : W.Entry)
    {D U : Set (Space 3)} (od : IsOpen D) (inside : D ⊆ interior W.region)
    (zero : W.mass 0 (Fin.cons φ B) D=0) (ou : IsOpen U) (bu : Bornology.IsBounded U)
    (cu : Convex ℝ U) (sub : U ⊆ D)
    (tangent : ∀ z ∈ U, z 0=0 → ∀ d ∈ flatDirectionsOn W.domain φ.val z, d 0=0)
    (hit : (plane ⁻¹' W.region).Nonempty) :
    (sectionWindow W hit).mass 0 (fun j => sectionEntry W hit (B j)) (plane ⁻¹' U) = 0 := by
  let C := plane ⁻¹' U
  let V := sectionWindow W hit
  let L := EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 3)
  let g : W.Entry := ⟨supportingHinge 0 normal 1 0,(convex_supportingHinge ..).subset (subset_univ _) W.convex⟩
  have zv := hinge_mass_zero W 0 B φ g od inside zero ou bu cu sub L 0
    (fun x _ => by simp [g,supportingHinge,normal,L,EuclideanSpace.inner_single_left]) tangent
  have mC : MeasurableSet C := (ou.preimage plane_embedding.continuous).measurableSet
  have image : plane '' C ⊆ interior W.region := (image_preimage_subset _ _).trans (sub.trans inside)
  have reg : C ⊆ interior V.region := interior_maximal (fun z hz => show plane z ∈ W.region from
    interior_subset (inside (sub hz))) (ou.preimage plane_embedding.continuous)
  have kink (z) (hz : z∈C) := supportingHinge_fiber (q:=(0:Space 3)) (v:=normal) (k:=1) (b:=0)
    W.isOpen W.convex (x:=plane z) (by simp [normal]) (W.subset (interior_subset (image (mem_image_of_mem _ hz))))
    (by simp [normal,plane,insertZero,EuclideanSpace.inner_single_left]) zero_le_one
  have fac := one_leaf_mass W V g B (fun j => sectionEntry W hit (B j)) 0 (1:ℝ≥0) (image_preimage_subset _ _)
    (fun _ _ _ => rfl) mC reg image kink
  have zz := measure_mono_null (image_preimage_subset plane U) zv
  rw [fac] at zz
  simpa [ENNReal.smul_def,smul_eq_mul] using zz

end AFEquality.Extrusion.PlaneFlux
