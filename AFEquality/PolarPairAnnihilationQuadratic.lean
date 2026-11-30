/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallLeafQuadratic
import AFEquality.PolarPairAnnihilationAlgebra

/-! Lebesgue normalization of the three-dimensional mixed measure of three
rank-one quadratic potentials. -/

noncomputable section
namespace AFEquality.Extrusion.PolarPair
open Set MeasureTheory Matrix MixedChartWindow
open scoped RealInnerProductSpace ENNReal NNReal
variable (W : MixedChartWindow 3)

private def outer (a : Space 3) : Space 3 →ₗ[ℝ] Space 3 :=
  (innerSL ℝ a).toLinearMap.smulRight a

private theorem quadratic_deriv (a x : Space 3) :
    HasFDerivAt (W.rankOneQuadratic a).val (innerSL ℝ (outer a x)) x := by
  have d := (((innerSL ℝ a).hasFDerivAt (x:=x)).pow 2).const_smul (1/2:ℝ)
  have fn : (W.rankOneQuadratic a).val = (1/2:ℝ) • (fun y => (innerSL ℝ a y)^2) := by
    funext y
    change ⟪y,a⟫^2/2 = (1/2:ℝ)*⟪a,y⟫^2
    rw [real_inner_comm y a]; ring
  have grad : innerSL ℝ (outer a x) = (1/2:ℝ) • ((2:ℕ) • (innerSL ℝ a x)^(2-1)) • innerSL ℝ a := by
    ext y
    simp [outer,smul_eq_mul,innerSL_apply_apply]
    ring
  rw [fn,grad]
  exact d

private theorem gram_det (v : Fin 3 → Space 3) (I : Finset (Fin 3)) :
    LinearMap.det (∑ j ∈ I, outer (v j)) =
      if I = Finset.univ then (Matrix.det (fun j k => v j k))^2 else 0 := by
  classical
  let A : Mat 3 := fun j k => v j k
  let mask : Fin 3 → ℝ := fun j => if j ∈ I then 1 else 0
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have gram : LinearMap.toMatrix e e (∑ j ∈ I, outer (v j)) =
      Aᵀ * diagonal mask * A := by
    ext a b
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal]
    simp [e, LinearMap.toMatrix_apply, outer, EuclideanSpace.inner_single_right,
      EuclideanSpace.basisFun_apply, A, mask, mul_ite, ite_mul, Finset.sum_filter, mul_comm]
  rw [← LinearMap.det_toMatrix e, gram, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_diagonal]
  by_cases h : I = Finset.univ
  · subst I; simp [mask,A,pow_two]
  · obtain ⟨j, hj⟩ := not_forall.mp (fun hall => h (Finset.eq_univ_iff_forall.mpr hall))
    have z : ∏ j, mask j = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by simp [mask,hj])
    simp [z,h]

private theorem diagonal_subsum (v : Fin 3 → Space 3) (I : Finset (Fin 3))
    {D : Set (Space 3)} (sub : D ⊆ W.domain) :
    mongeAmpereMass W.domain D (∑ j ∈ I, (W.rankOneQuadratic (v j)).val) =
      |LinearMap.det (∑ j ∈ I, outer (v j))| * volume.real D := by
  let f := ∑ j ∈ I, (W.rankOneQuadratic (v j)).val
  let A := ∑ j ∈ I, outer (v j)
  have diff (x) : HasFDerivAt f (innerSL ℝ (A x)) x := by
    simpa only [f,A,LinearMap.sum_apply,map_sum] using
      (HasFDerivAt.sum fun j (_ : j ∈ I) => quadratic_deriv W (v j) x)
  have cv : ConvexOn ℝ W.domain f := by
    unfold f
    clear diff
    induction I using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact convexOn_const (0:ℝ) W.convex
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]; exact (W.rankOneQuadratic (v j)).property.add ih
  have fiber (x) (hx : x ∈ D) (p : Space 3) :
      innerSL ℝ p ∈ subgradOn W.domain f x ↔ p = A x := by
    have unique (L : Space 3 →L[ℝ] ℝ) (hL : L ∈ subgradOn W.domain f x) : L = innerSL ℝ (A x) := by
      have loc := ((subgradOn_iff_min ..).mp hL).isLocalMin (W.isOpen.mem_nhds (sub hx))
      exact (sub_eq_zero.mp (loc.hasFDerivAt_eq_zero ((diff x).sub L.hasFDerivAt))).symm
    constructor
    · exact fun h => (InnerProductSpace.toDual ℝ (Space 3)).injective (unique _ h)
    · rintro rfl
      obtain ⟨L,hL⟩ := subgradOn_nonempty W.isOpen cv (sub hx)
      exact unique L hL ▸ hL
  have slopes : {p : Space 3 | innerSL ℝ p ∈ subgradientImage W.domain D f} = A '' D := by
    ext p
    exact exists_congr fun x => and_congr_right fun hx => (fiber x hx p).trans eq_comm
  change volume.real _ = _
  rw [Measure.real,slopes,Measure.addHaar_image_linearMap,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

theorem three_quadratics (i : Fin 4) (v : Fin 3 → Space 3) {U : Set (Space 3)}
    (op : IsOpen U) :
    (W.mass i (fun j => W.rankOneQuadratic (v j))).real U =
      (Matrix.det (fun j k => v j k))^2/6 * volume.real (U ∩ interior W.region) := by
  classical
  rw [W.mass_open i _ op, mixedMongeAmpereMass]
  simp_rw [diagonal_subsum W v _ (inter_subset_right.trans (interior_subset.trans W.subset)), gram_det]
  rw [Finset.sum_eq_single (Finset.univ : Finset (Fin 3))]
  · simp [abs_of_nonneg (sq_nonneg (Matrix.det (fun j k => v j k))), Nat.factorial] <;> ring
  · intro I _ h; simp [h]
  · simp

end AFEquality.Extrusion.PolarPair
