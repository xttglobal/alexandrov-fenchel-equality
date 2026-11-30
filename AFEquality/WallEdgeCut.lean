/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallEdgeExtension
import AFEquality.AffineChartTests
import AFEquality.WallLeafQuadratic

/-! Identification of a half-plane cut with the tensor of a convex one-sided extension. -/

noncomputable section
namespace AFEquality.WallEdge
open Set Filter MeasureTheory
open Extrusion Extrusion.WallLeaf Extrusion.MixedChartWindow
open scoped Topology RealInnerProductSpace

variable (V : MixedChartWindow 2) (i : Fin 3)

private theorem pair_fibers {f h g : V.Entry} {D : Set (Space 2)} (md : MeasurableSet D)
    (same : ∀ x ∈ D, x ∈ interior V.region → subgradOn V.domain f.val x = subgradOn V.domain h.val x) :
    pairMass V i f g D = pairMass V i h g D := by
  unfold pairMass mass
  rw [Measure.restrict_apply md,Measure.restrict_apply md]
  apply bodyChartMeasure_eq_of_slopeFibers
  intro j x hx
  refine Fin.cases ?_ (fun _ => rfl) j
  simp only [Function.comp_apply,Fin.cons_zero,representative_fiber V i _ hx.2,same x hx.1 hx.2]

private theorem pair_affine_zero (p : Space 2 →L[ℝ] ℝ) (b : ℝ) (g : V.Entry)
    {D : Set (Space 2)} (md : MeasurableSet D) : pairMass V i (V.affineEntry p b) g D = 0 := by
  let μ := pairMass V i (V.affineEntry p b) g
  let A := D ∩ interior V.region
  have ma : MeasurableSet A := md.inter isOpen_interior.measurableSet
  have inside : μ D = μ A := by
    unfold μ pairMass mass
    rw [Measure.restrict_apply md,Measure.restrict_apply ma]
    congr 1
    exact (inter_eq_left.mpr inter_subset_right).symm
  change μ D = 0
  rw [inside,ma.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top μ A)]
  apply le_antisymm _ bot_le
  refine iSup₂_le fun K inc => iSup_le fun ck => ?_
  exact (V.affine_mass_compact i (fun _ => g) p b ck (inc.trans inter_subset_right)).le

private theorem affine_fiber (p : Space 2 →L[ℝ] ℝ) (b : ℝ) {x : Space 2}
    (hx : x ∈ V.domain) : subgradOn V.domain (V.affineEntry p b).val x = {p} := by
  ext q
  constructor
  · intro hq
    have loc := ((subgradOn_iff_min ..).mp hq).isLocalMin (V.isOpen.mem_nhds hx)
    exact (sub_eq_zero.mp (loc.hasFDerivAt_eq_zero ((p.hasFDerivAt.add_const b).sub q.hasFDerivAt))).symm
  · intro hq
    have eq : q=p := hq
    subst q
    intro y _
    change p x+b+p (y-x) ≤ p y+b
    rw [map_sub]; linarith

/-- Every bilinear coefficient of the upper open-half cut is the
coefficient of a full canonical mixed Hessian. Choosing the upper extreme
slope guarantees that the extension has zero mass on the seam itself. -/
theorem tensor_extendHalf_eq (u : V.Entry) (n p : Space 2 →L[ℝ] ℝ) (b : ℝ)
    (minor : ∀ y ∈ V.domain, p y+b ≤ u.val y)
    (edge : ∀ y ∈ V.domain, n y=0 → u.val y=p y+b)
    (v : Space 2) (unit : n v=1)
    (maximal : ∀ x ∈ V.domain, n x=0 → ∀ q ∈ subgradOn V.domain u.val x, q v ≤ p v) :
    let F : V.Entry := ⟨extendHalf n p b u.val,convexOn_extendHalf V.isOpen u.property n p b minor edge⟩
    ∀ a w : Space 2, (V.mixedHessianTensor i (fun _ => u) a w).restrict {x | 0<n x} =
      V.mixedHessianTensor i (fun _ => F) a w := by
  let F : V.Entry := ⟨extendHalf n p b u.val,convexOn_extendHalf V.isOpen u.property n p b minor edge⟩
  let H := {x | 0<n x}
  have oh : IsOpen H := isOpen_lt continuous_const n.continuous
  let A := V.affineEntry p b
  have upper (x) (hx : x ∈ H) (dom : x ∈ V.domain) :
      subgradOn V.domain F.val x = subgradOn V.domain u.val x := by
    apply subgradOn_eq_of_eventuallyEq V.isOpen V.isOpen F.property u.property dom dom
    filter_upwards [oh.mem_nhds hx] with y hy using if_pos hy
  have lower (x) (hx : x ∉ H) (dom : x ∈ V.domain) :
      subgradOn V.domain F.val x = subgradOn V.domain A.val x := by
    change ¬0 < n x at hx
    rcases lt_or_eq_of_le (le_of_not_gt hx) with neg|eq
    · apply subgradOn_eq_of_eventuallyEq V.isOpen V.isOpen F.property A.property dom dom
      filter_upwards [n.continuous.continuousAt.eventually_lt continuousAt_const neg] with y hy using if_neg hy.le.not_gt
    · exact (extendHalf_subgrad_singleton V.isOpen n p b minor dom eq (edge x dom eq) unit
        (maximal x dom eq)).trans (affine_fiber V p b dom).symm
  have split (w : Space 2) (D : Set (Space 2)) (md : MeasurableSet D) :
      pairMass V i F (V.rankOneQuadratic w) D = pairMass V i u (V.rankOneQuadratic w) (D ∩ H) := by
    let g := V.rankOneQuadratic w
    have eq := pair_fibers V i (g := g) (md.inter oh.measurableSet)
      (fun x hx hreg => upper x hx.2 (V.subset (interior_subset hreg)))
    have z := pair_fibers V i (g := g) (md.diff oh.measurableSet)
      (fun x hx hreg => lower x hx.2 (V.subset (interior_subset hreg)))
    rw [pair_affine_zero V i p b g (md.diff oh.measurableSet)] at z
    rw [← measure_inter_add_sdiff D oh.measurableSet,z,add_zero,eq]
  let T (U : V.Entry) := V.mixedHessianTensor i (fun _ => U)
  change ∀ a w, (T u a w).restrict H = T F a w
  intro a w
  ext D md
  rw [VectorMeasure.restrict_apply _ oh.measurableSet md]
  have diag (k : Space 2) : T u k k (D ∩ H) = T F k k D := by
    simp only [T,V.mixedHessianTensor_diagonal,Measure.toSignedMeasure_apply_measurable md,
      Measure.toSignedMeasure_apply_measurable (md.inter oh.measurableSet)]
    change (pairMass V i (V.rankOneQuadratic k) u).real (D ∩ H) =
      (pairMass V i (V.rankOneQuadratic k) F).real D
    rw [pairMass_comm V i _ u,pairMass_comm V i _ F,Measure.real,Measure.real,split k D md]
  have sum := diag (a+w)
  have sy (U : V.Entry) : T U w a = T U a w := V.mixedHessianTensor_symm ..
  simp only [map_add,LinearMap.add_apply,_root_.add_apply,sy] at sum
  change T u a w (D ∩ H) = T F a w D
  linarith only [sum,diag a,diag w]

end AFEquality.WallEdge
