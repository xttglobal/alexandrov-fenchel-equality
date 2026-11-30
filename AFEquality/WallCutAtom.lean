/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallLeafMass
import AFEquality.PointSlot
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! Vanishing of the point mass at a crossing of two wall chords. -/

noncomputable section
namespace AFEquality.Extrusion.WallCut
open Set Filter MeasureTheory MixedChartWindow
open scoped RealInnerProductSpace Topology

/-- On a singleton, a slot with a singleton slope fiber can be replaced by
a point body. Its mixed area measure vanishes in every dimension. -/
theorem zero_mass_of_singleton_fiber {m : ℕ} (i : Fin (m+2))
    (B : Fin (m+1) → Body (m+2)) (j : Fin (m+1)) (x p : Space (m+1))
    (fiber : chartSlopeFiber i (B j) x = {p}) : bodyChartMeasure i B {x} = 0 := by
  classical
  let v := insertZero i p
  let P := Function.update B j (pointBody v)
  have face (u : Space (m+2)) : exposedFace (pointBody v) u = {v} := by
    ext z
    change (z ∈ ({v} : Set _) ∧ ⟪u,z⟫ = h (pointBody v) u) ↔ z ∈ ({v} : Set _)
    simp only [mem_singleton_iff,h_point]
    exact ⟨And.left,fun eq => ⟨eq,eq ▸ rfl⟩⟩
  have repl : bodyChartMeasure i B {x} = bodyChartMeasure i P {x} := by
    apply bodyChartMeasure_eq_of_slopeFibers
    rintro a _ rfl
    by_cases e : a = j
    · subst a
      rw [fiber,show P j = _ from Function.update_self ..,chartSlopeFiber,face,image_singleton]
      rw [show dropCoordinate i v = p from drop_insertZero i p]
    · rw [show P a = B a from Function.update_of_ne e ..]
  have zero : (mixedAreaMeasure P).toMeasure = 0 :=
    (mixedAreaMeasure_represents P).unique (mixedAreaMeasure_zero_of_point j v (Function.update_self ..))
  rw [repl]
  simp [bodyChartMeasure,chartWeightedMeasure,zero]

/-- Every coefficient of the canonical tensor has zero point mass. The
rank-one quadratic test slot is differentiable even when its partners are
arbitrary convex functions. -/
theorem tensor_singleton {m : ℕ} (W : MixedChartWindow (m+1)) (i : Fin (m+2))
    (B : Fin m → W.Entry) {x : Space (m+1)} (hx : x ∈ interior W.region)
    (v w : Space (m+1)) : W.mixedHessianTensor i B v w {x} = 0 := by
  have diag (a : Space (m+1)) : W.mixedHessianTensor i B a a {x} = 0 := by
    let q := W.rankOneQuadratic a
    let F : Fin (m+1) → W.Entry := Fin.cons q B
    let K := W.representative i ∘ F
    let Q := chartFunction i (K 0)
    have eq : Q =ᶠ[𝓝 x] q.val :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds hx) (fun y hy => W.representative_eq i q (interior_subset hy))
    have dq : DifferentiableAt ℝ q.val x := by
      have e : q.val = fun z => (innerSL ℝ a z)^2/2 := by
        funext z; change ⟪z,a⟫^2/2 = ⟪a,z⟫^2/2; rw [real_inner_comm z a]
      rw [e]; fun_prop
    let p := (InnerProductSpace.toDual ℝ (Space (m+1))).symm (fderiv ℝ q.val x)
    have dp : HasFDerivAt Q (innerSL ℝ p) x := by
      have h : innerSL ℝ p = fderiv ℝ q.val x := (InnerProductSpace.toDual ℝ _).apply_symm_apply _
      rw [h]; exact dq.hasFDerivAt.congr_of_eventuallyEq eq
    have uniq {L : Space (m+1) →L[ℝ] ℝ} (hL : L ∈ subgradOn univ Q x) : L = innerSL ℝ p := by
      have loc := ((subgradOn_iff_min ..).mp hL).isLocalMin (isOpen_univ.mem_nhds (mem_univ x))
      exact (sub_eq_zero.mp (loc.hasFDerivAt_eq_zero (dp.sub L.hasFDerivAt))).symm
    have fiber : chartSlopeFiber i (K 0) x = {p} := by
      ext z
      change (_ ∈ dropCoordinate i '' exposedFace (K 0) (chartVector i x)) ↔ _
      rw [← subgrad_chartFunction_iff,mem_singleton_iff]
      constructor
      · exact fun h => (InnerProductSpace.toDual ℝ _).injective (uniq h)
      · rintro rfl
        obtain ⟨L,hL⟩ := subgradOn_nonempty isOpen_univ (convexOn_chartFunction i (K 0)) (mem_univ x)
        exact uniq hL ▸ hL
    rw [W.mixedHessianTensor_diagonal,Measure.toSignedMeasure_apply_measurable (measurableSet_singleton x)]
    change ((bodyChartMeasure i K).restrict (interior W.region) {x}).toReal = 0
    rw [Measure.restrict_apply (measurableSet_singleton x),inter_eq_left.mpr (singleton_subset_iff.mpr hx),
      zero_mass_of_singleton_fiber i K 0 x p fiber,ENNReal.toReal_zero]
  have bound := W.mixedHessianTensor_abs_le i B v w (measurableSet_singleton x)
  rw [diag,diag,add_zero,zero_div] at bound
  exact abs_nonpos_iff.mp bound

end AFEquality.Extrusion.WallCut
