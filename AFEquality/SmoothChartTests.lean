/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CompactChartPairs
import AFEquality.DirectionalHessian

/-! Every compactly supported twice continuously differentiable test is a global difference of convex functions realized by a compact chart change. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AFEquality.Extrusion
open Set MeasureTheory
variable {m : ℕ}

/-- The smooth test's second derivative is globally bounded. -/
theorem compact_smooth_dc (ζ : Space (m+1) → ℝ) (smooth : ContDiff ℝ 2 ζ) (hc : HasCompactSupport ζ) :
    ∃ F G : Space (m+1) → ℝ, ConvexOn ℝ univ F ∧ ConvexOn ℝ univ G ∧ ζ=F-G := by
  let A := actualHessian ζ
  have ca : Continuous A := ((smooth.fderiv_right (m:=1) (by decide)).fderiv_right (m:=0) (by decide)).continuous
  have compact : HasCompactSupport A := (hc.fderiv ℝ).fderiv ℝ
  have compactRange : IsCompact (A '' tsupport A) := compact.image ca
  have bounded : Bornology.IsBounded (A '' tsupport A) := compactRange.isBounded
  obtain ⟨r,rBound⟩ := bounded.subset_ball 0
  have bound (x) (hx : x ∈ tsupport A) : ‖A x‖ ≤ r := by
    have d : dist (A x) 0 < r := rBound ⟨x,hx,rfl⟩
    rw [dist_zero_right (A x)] at d
    exact d.le
  let R := max 0 r
  have rp : 0 ≤ R := le_max_left _ _
  have bound' (x : Space (m+1)) : ‖A x‖ ≤ R := by
    by_cases mem : x ∈ tsupport A
    · exact (bound x mem).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport mem,ContinuousLinearMap.opNorm_zero]; exact rp
  let zero : Space (m+1) → ℝ := fun _ => 0
  let C : Space (m+1) →L[ℝ] Space (m+1) →L[ℝ] ℝ := 0
  have one := (convexOn_quadratic_sandwich ζ smooth convex_univ C R (fun x _ => by simpa [C] using bound' x)).1
  have two := (convexOn_quadratic_sandwich zero contDiff_const convex_univ C R (fun x _ => by simpa [zero,C,actualHessian,ContinuousLinearMap.opNorm_zero] using rp)).1
  refine ⟨_,_,one,two,?_⟩
  funext x
  change ζ x = (ζ x-_) - (0-_)
  ring

theorem smooth_chart_realization (i : Fin (m+2)) (ζ : Space (m+1) → ℝ)
    (smooth : ContDiff ℝ 2 ζ) (hc : HasCompactSupport ζ) :
    ∃ P Q : Body (m+2), (∀ x, chartFunction i P x-chartFunction i Q x = ζ x) ∧
      EqOn (sphereSupport P) (sphereSupport Q) (range (gnomonic i))ᶜ := by
  obtain ⟨F,G,cf,cg,diff⟩ := compact_smooth_dc ζ smooth hc
  rw [diff] at hc
  obtain ⟨P,Q,eq,off⟩ := compact_difference_chart_realization i F G cf cg hc
  exact ⟨P,Q,fun x => (eq x).trans (congrFun diff x).symm,off⟩

end AFEquality.Extrusion
