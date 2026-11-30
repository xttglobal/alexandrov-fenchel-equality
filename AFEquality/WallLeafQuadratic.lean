/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallLeaf
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! Lebesgue normalization of planar rank-one quadratic tests. -/

noncomputable section
namespace AFEquality.Extrusion.WallLeaf
open Set MeasureTheory MixedChartWindow
open scoped RealInnerProductSpace NNReal ENNReal Topology

variable (V : MixedChartWindow 2)

private def sqMap (a : Space 2) : Space 2 →ₗ[ℝ] Space 2 :=
  (innerSL ℝ a).toLinearMap.smulRight a

private theorem rank_deriv (a x : Space 2) :
    HasFDerivAt (V.rankOneQuadratic a).val (innerSL ℝ (sqMap a x)) x := by
  have d := (((innerSL ℝ a).hasFDerivAt (x:=x)).pow 2).const_smul (1/2:ℝ)
  have fn : (V.rankOneQuadratic a).val = (1/2:ℝ) • (fun y => (innerSL ℝ a y)^2) := by
    funext y
    change ⟪y,a⟫^2/2 = (1/2:ℝ)*⟪a,y⟫^2
    rw [real_inner_comm y a]; ring
  have grad : innerSL ℝ (sqMap a x) = (1/2:ℝ) • ((2:ℕ) • (innerSL ℝ a x)^(2-1)) • innerSL ℝ a := by
    ext y
    simp [sqMap,smul_eq_mul,innerSL_apply_apply]
    ring
  rw [fn,grad]
  exact d

def wedge (a b : Space 2) : ℝ := a 0*b 1-a 1*b 0

private theorem sq_det (a b : Space 2) :
    LinearMap.det (sqMap a + sqMap b) = wedge a b ^ 2 := by
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix e,Matrix.det_fin_two]
  simp [e,LinearMap.toMatrix_apply,sqMap,EuclideanSpace.inner_single_right,
    EuclideanSpace.basisFun_apply,wedge]
  ring

private theorem sq_det_one (a : Space 2) : LinearMap.det (sqMap a) = 0 := by
  simpa [sqMap,wedge] using sq_det a 0

private theorem diagonal_linear_gradient (i : Fin 3) (f : V.Entry) (A : Space 2 →ₗ[ℝ] Space 2)
    (der : ∀ x, HasFDerivAt f.val (innerSL ℝ (A x)) x) {D : Set (Space 2)}
    (ms : MeasurableSet D) (inc : D ⊆ interior V.region) :
    (V.mass i (fun _ => f)).real D = |LinearMap.det A| * volume.real D := by
  let K := V.representative i f
  have mass : V.mass i (fun _ => f) D = bodyChartMeasure i (fun _ => K) D := by
    change (bodyChartMeasure i (fun _ => K)).restrict (interior V.region) D = _
    rw [Measure.restrict_apply ms,inter_eq_left.mpr inc]
  have fiber (x) (hx : x ∈ D) (p : Space 2) :
      innerSL ℝ p ∈ subgradOn univ (chartFunction i K) x ↔ p = A x := by
    have source := representative_fiber V i f (inc hx)
    have inside := V.subset (interior_subset (inc hx))
    have unique (L : Space 2 →L[ℝ] ℝ) (hL : L ∈ subgradOn V.domain f.val x) : L = innerSL ℝ (A x) := by
      have loc := ((subgradOn_iff_min ..).mp hL).isLocalMin (V.isOpen.mem_nhds inside)
      exact (sub_eq_zero.mp (loc.hasFDerivAt_eq_zero ((der x).sub L.hasFDerivAt))).symm
    rw [subgrad_chartFunction_iff]
    change p ∈ chartSlopeFiber i (V.representative i f) x ↔ _
    rw [source,mem_setOf_eq]
    constructor
    · exact fun h => (InnerProductSpace.toDual ℝ (Space 2)).injective (unique _ h)
    · rintro rfl
      obtain ⟨L,hL⟩ := subgradOn_nonempty V.isOpen f.property inside
      exact unique L hL ▸ hL
  have im : euclideanSlopes (chartFunction i K) D = A '' D := by
    ext p
    change (∃ x ∈ D, innerSL ℝ p ∈ _) ↔ ∃ x ∈ D, A x = p
    exact exists_congr fun x => and_congr_right fun hx => (fiber x hx p).trans eq_comm
  rw [Measure.real,mass,diagonal_bodyChartMeasure,im,Measure.addHaar_image_linearMap,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

abbrev pairMass (i : Fin 3) (f g : V.Entry) := V.mass i (Fin.cons f (fun _ => g))

theorem pairMass_comm (i : Fin 3) (f g : V.Entry) : pairMass V i f g = pairMass V i g f := by
  have cons (a : V.Entry) : (fun _ : Fin 1 => a) = Fin.cons a (Fin.elim0 : Fin 0 → V.Entry) := by
    funext j; fin_cases j; rfl
  unfold pairMass
  rw [cons g,cons f,mass_swap]

private theorem pairMass_self (i : Fin 3) (a : V.Entry) : pairMass V i a a = V.mass i (fun _ => a) := by
  congr 1

theorem pair_quadratic (i : Fin 3) (a b : Space 2) {D : Set (Space 2)}
    (ms : MeasurableSet D) (inc : D ⊆ interior V.region) :
    (pairMass V i (V.rankOneQuadratic a) (V.rankOneQuadratic b)).real D =
      wedge a b ^ 2 / 2 * volume.real D := by
  let f := V.rankOneQuadratic a
  let g := V.rankOneQuadratic b
  let s := V.addEntry f g
  have der (x) : HasFDerivAt s.val (innerSL ℝ ((sqMap a + sqMap b) x)) x := by
    simpa [s,addEntry,f,g,map_add] using (rank_deriv V a x).add (rank_deriv V b x)
  have add (u : V.Entry) : pairMass V i s u = pairMass V i f u + pairMass V i g u :=
    V.mass_add i f g s _ (fun _ _ => rfl)
  have right (u : V.Entry) : pairMass V i u s = pairMass V i u f + pairMass V i u g := by
    rw [pairMass_comm V i u s,add,pairMass_comm V i f u,pairMass_comm V i g u]
  have e : (pairMass V i s s).real D = (pairMass V i f f).real D + (pairMass V i f g).real D +
      ((pairMass V i f g).real D + (pairMass V i g g).real D) := by
    rw [add,right,right,pairMass_comm V i g f]
    simp only [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _)]
  rw [pairMass_self,pairMass_self,pairMass_self,diagonal_linear_gradient V i s _ der ms inc,
    diagonal_linear_gradient V i f _ (rank_deriv V a) ms inc,
    diagonal_linear_gradient V i g _ (rank_deriv V b) ms inc,
    sq_det,sq_det_one,sq_det_one,abs_zero,abs_of_nonneg (sq_nonneg _)] at e
  linarith only [e]


def windowVolume : Measure (Space 2) := volume.restrict (interior V.region)

instance : IsFiniteMeasure (windowVolume V) :=
  ⟨by rw [windowVolume,Measure.restrict_apply_univ]; exact (measure_mono interior_subset).trans_lt V.compact.measure_lt_top⟩

/-- The coefficient tensor of a rank-one quadratic has constant density.
The computation uses only the determinant of the two linear gradient maps. -/
theorem quadratic_tensor (i : Fin 3) (a v w : Space 2) :
    V.mixedHessianTensor i (fun _ => V.rankOneQuadratic a) v w =
      (wedge v a * wedge w a / 2) • (windowVolume V).toSignedMeasure := by
  let T := V.mixedHessianTensor i (fun _ => V.rankOneQuadratic a)
  ext E ms
  let D := E ∩ interior V.region
  have md : MeasurableSet D := ms.inter isOpen_interior.measurableSet
  have vol : (windowVolume V).real E = volume.real D := measureReal_restrict_apply ms
  have diag (b : Space 2) : T b b E = wedge b a ^ 2 / 2 * volume.real D := by
    rw [show T b b = _ from V.mixedHessianTensor_diagonal i (fun _ => V.rankOneQuadratic a) b,
      Measure.toSignedMeasure_apply_measurable ms]
    have e : pairMass V i (V.rankOneQuadratic b) (V.rankOneQuadratic a) E =
        pairMass V i (V.rankOneQuadratic b) (V.rankOneQuadratic a) D := by
      unfold pairMass MixedChartWindow.mass
      rw [Measure.restrict_apply ms,Measure.restrict_apply md,inter_eq_left.mpr (inter_subset_right : D ⊆ _)]
    exact (congrArg ENNReal.toReal e).trans (pair_quadratic V i b a md inter_subset_right)
  have both := diag (v+w)
  have sym : T w v = T v w := V.mixedHessianTensor_symm i _ w v
  have expand : wedge (v+w) a = wedge v a + wedge w a := by simp [wedge]; ring
  simp only [map_add,LinearMap.add_apply,_root_.add_apply,sym,expand] at both
  change T v w E = _ * (windowVolume V).toSignedMeasure E
  have eval := Measure.toSignedMeasure_apply_measurable (μ:=windowVolume V) ms
  rw [eval,vol]
  linarith only [both,diag v,diag w]

end AFEquality.Extrusion.WallLeaf
