/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.LocalMongeAmpereIBP
import AFEquality.HessianCalculus
import AFEquality.WallLeaf
import AFEquality.NullExtremeInteriorBending

/-! The one-dimensional Alexandrov measure on a compact line
window represents the distributional second derivative on its interior. -/

noncomputable section
namespace AFEquality.Extrusion.PolarPair
open Set MeasureTheory MixedChartWindow NullExtremeInterior
open scoped RealInnerProductSpace ContDiff

abbrev lineCoord : Space 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)

theorem lineCoord_volume : MeasurePreserving lineCoord volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))

variable (V : MixedChartWindow 1)

private theorem axis_quadratic_deriv (x : Space 1) :
    HasFDerivAt (V.rankOneQuadratic (coordinateAxis 0)).val (innerSL ℝ x) x := by
  let L := lineCoord.toContinuousLinearMap
  have d := ((L.hasFDerivAt (x:=x)).pow 2).const_smul (1/2:ℝ)
  have fn : (V.rankOneQuadratic (coordinateAxis 0)).val = (1/2:ℝ) • (fun y => (L y)^2) := by
    funext y
    simp [rankOneQuadratic,coordinateAxis,EuclideanSpace.inner_single_right,L,lineCoord]
    ring
  have grad : innerSL ℝ x = (1/2:ℝ) • ((2:ℕ) • (L x)^(2-1)) • L := by
    ext y
    simp [innerSL_apply_apply,PiLp.inner_apply,L,lineCoord,smul_eq_mul,real_inner_comm]
    ring
  rw [fn,grad]; exact d

def lineVolume : Measure (Space 1) := volume.restrict (interior V.region)
instance : IsFiniteMeasure (lineVolume V) :=
  ⟨by rw [lineVolume,Measure.restrict_apply_univ]; exact (measure_mono interior_subset).trans_lt V.compact.measure_lt_top⟩

private theorem axis_mass :
    V.mass 0 (fun _ => V.rankOneQuadratic (coordinateAxis 0)) = lineVolume V := by
  let f := V.rankOneQuadratic (coordinateAxis 0)
  let B := V.representative 0 f
  ext U mu
  let D := U ∩ interior V.region
  have ms : MeasurableSet D := mu.inter isOpen_interior.measurableSet
  have eq (x) (hx : x ∈ D) (p : Space 1) :
      innerSL ℝ p ∈ subgradOn univ (chartFunction 0 B) x ↔ p = x := by
    have source := WallLeaf.representative_fiber V 0 f hx.2
    have ind := V.subset (interior_subset hx.2)
    have unique (L : Space 1 →L[ℝ] ℝ) (hL : L ∈ subgradOn V.domain f.val x) : L = innerSL ℝ x := by
      have loc := ((subgradOn_iff_min ..).mp hL).isLocalMin (V.isOpen.mem_nhds ind)
      exact (sub_eq_zero.mp (loc.hasFDerivAt_eq_zero ((axis_quadratic_deriv V x).sub L.hasFDerivAt))).symm
    rw [subgrad_chartFunction_iff]
    change p ∈ chartSlopeFiber 0 (V.representative 0 f) x ↔ _
    rw [source,mem_setOf_eq]
    constructor
    · exact fun h => (InnerProductSpace.toDual ℝ (Space 1)).injective (unique _ h)
    · rintro rfl
      obtain ⟨L,hL⟩ := subgradOn_nonempty V.isOpen f.property ind
      exact unique L hL ▸ hL
  have slopes : euclideanSlopes (chartFunction 0 B) D = D := by
    ext p
    change (∃ x ∈ D, innerSL ℝ p ∈ _) ↔ p ∈ D
    constructor
    · rintro ⟨x,hx,hp⟩; exact (eq x hx p).mp hp ▸ hx
    · exact fun h => ⟨p,h,(eq p h p).mpr rfl⟩
  change (bodyChartMeasure 0 (fun _ => B)).restrict (interior V.region) U =
    volume.restrict (interior V.region) U
  rw [Measure.restrict_apply mu,Measure.restrict_apply mu,diagonal_bodyChartMeasure,slopes]

/-- The bending measure, pushed forward to the real line coordinate. -/
def bendMeasure (g : V.Entry) : Measure ℝ := (V.mass 0 (fun _ => g)).map lineCoord

instance (g : V.Entry) : IsFiniteMeasure (bendMeasure V g) := by unfold bendMeasure; infer_instance

/-- Three potential values, at the center and one unit to each side, bound
all subgradients above the window and hence the total bending mass. -/
theorem bendMeasure_bound (g : V.Entry) (M : ℝ)
    (dom : ∀ x ∈ interior V.region, ∀ t : ℝ, |t| ≤ 1 → x + t • coordinateAxis 0 ∈ V.domain)
    (bd : ∀ x ∈ interior V.region, ∀ t : ℝ, |t| ≤ 1 → |g.val (x+t • coordinateAxis 0)| ≤ M) :
    bendMeasure V g univ ≤ volume (lineCoord ⁻¹' Icc (-2*M) (2*M)) := by
  let a := coordinateAxis (0 : Fin 1)
  let K := V.representative 0 g
  rw [bendMeasure,Measure.map_apply lineCoord.continuous.measurable MeasurableSet.univ,preimage_univ]
  change (bodyChartMeasure 0 (fun _ => K)).restrict (interior V.region) univ ≤ _
  rw [Measure.restrict_apply_univ,diagonal_bodyChartMeasure]
  apply measure_mono
  rintro p ⟨x,hx,hp⟩
  rw [subgrad_chartFunction_iff] at hp
  change p ∈ chartSlopeFiber 0 (V.representative 0 g) x at hp
  rw [WallLeaf.representative_fiber V 0 g hx] at hp
  have pos := hp (x+(1:ℝ) • a) (dom x hx 1 (by norm_num))
  have neg := hp (x+(-1:ℝ) • a) (dom x hx (-1) (by norm_num))
  have eval : (innerSL ℝ p) a = lineCoord p := by
    simp [a,coordinateAxis,innerSL_apply_apply,EuclideanSpace.inner_single_right,lineCoord]
  simp only [add_sub_cancel_left,map_smul,smul_eq_mul,eval,one_mul,neg_one_mul] at pos neg
  have z := abs_le.mp (bd x hx 0 (by norm_num))
  have h₁ := abs_le.mp (bd x hx 1 (by norm_num))
  have h₂ := abs_le.mp (bd x hx (-1) (by norm_num))
  simp only [zero_smul,add_zero] at z
  change -2*M ≤ lineCoord p ∧ lineCoord p ≤ 2*M
  change g.val x+lineCoord p ≤ g.val (x+(1:ℝ) • coordinateAxis 0) at pos
  change g.val x + -lineCoord p ≤ g.val (x+(-1:ℝ) • coordinateAxis 0) at neg
  constructor <;> linarith

theorem bendMeasure_isBendOn (g : V.Entry) :
    IsBendOn (g.val ∘ lineCoord.symm) (lineCoord '' interior V.region) (bendMeasure V g) := by
  intro ζ ct cs inc
  let L := lineCoord.toContinuousLinearMap
  let φ := ζ ∘ lineCoord
  have cφ : ContDiff ℝ ∞ φ := ct.comp L.contDiff
  have sc : HasCompactSupport φ := cs.comp_homeomorph lineCoord.toHomeomorph
  have sub : tsupport φ ⊆ interior V.region := by
    intro x hx
    obtain ⟨y,hy,eq⟩ := inc (tsupport_comp_subset_preimage ζ lineCoord.continuous hx)
    exact lineCoord.injective eq ▸ hy
  have e := V.mixed_monge_ampere_integration_by_parts 0 (Fin.elim0 : Fin 0 → V.Entry) g φ
    (cφ.of_le (by decide)) sc sub
  have coeff : V.coefficient 0 (Fin.elim0 : Fin 0 → V.Entry) 0 0 = (lineVolume V).toSignedMeasure := by
    rw [coefficient,V.mixedHessianTensor_diagonal]
    congr 1
    convert axis_mass V using 1
    congr 1
    funext j; fin_cases j; rfl
  have row : Fin.cons g Fin.elim0 = (fun _ : Fin 1 => g) := by funext j; fin_cases j; rfl
  change (∫ x, φ x ∂V.mass 0 (Fin.cons g Fin.elim0)) =
    ∑ a : Fin 1, ∑ b : Fin 1, ∫ᵛ x, g.val x * component (actualHessian φ) a b x
      ∂•(V.coefficient 0 (Fin.elim0 : Fin 0 → V.Entry) a b) at e
  simp only [Fin.sum_univ_one,coeff,scalar_signed_integral,row] at e
  have eval (x : Space 1) : component (actualHessian φ) 0 0 x = deriv (deriv ζ) (lineCoord x) := by
    let a := coordinateAxis (0 : Fin 1)
    have unit : L a = 1 := by simp [L,a,lineCoord,coordinateAxis]
    have first (v : ℝ → ℝ) (cv : Differentiable ℝ v) (x : Space 1) :
        fderiv ℝ (v ∘ L) x a = deriv v (L x) := by
      rw [fderiv_comp x (cv (L x)) L.differentiableAt,L.fderiv,ContinuousLinearMap.comp_apply,unit]
      exact fderiv_apply_one_eq_deriv ..
    have firstφ : (fun x => fderiv ℝ φ x a) = deriv ζ ∘ L :=
      funext (first ζ (ct.differentiable (by simp)))
    rw [show component (actualHessian φ) 0 0 x =
      fderiv ℝ (fun t => fderiv ℝ φ t a) x a from
        (fderiv_direction φ (cφ.of_le (by decide)) x a a).symm, firstφ]
    exact first _ ((contDiff_infty_iff_deriv.mp ct).2.differentiable (by simp)) x
  simp_rw [eval] at e
  rw [bendMeasure,integral_map lineCoord.continuous.aemeasurable ct.continuous.aestronglyMeasurable]
  refine e.trans ?_
  change (∫ x in interior V.region, _) = _
  have van (x : Space 1) (hx : x ∉ interior V.region) : deriv (deriv ζ) (lineCoord x) = 0 :=
    deriv_of_notMem_tsupport fun h => hx (by
      obtain ⟨y,hy,eq⟩ := inc (tsupport_deriv_subset h)
      exact lineCoord.injective eq ▸ hy)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => mul_eq_zero_of_right _ (van x hx))]
  simpa only [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] using
    lineCoord_volume.integral_comp lineCoord.toHomeomorph.measurableEmbedding
      (fun s => (g.val ∘ lineCoord.symm) s * deriv (deriv ζ) s)

end AFEquality.Extrusion.PolarPair
