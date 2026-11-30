/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.TouchingSpan
import AFEquality.Subgradients
import Mathlib.Analysis.InnerProductSpace.Dual

/-! The chart `x ↦ h_K(x,-1)` of an arbitrary body. Coordinate `i` plays
the role of the last coordinate. -/

noncomputable section
namespace AFEquality.Extrusion
open Set
open scoped RealInnerProductSpace
variable {n : ℕ}

def chartVector (i : Fin (n+1)) (x : Space n) : Space (n+1) :=
  insertZero i x - PiLp.single 2 i 1

def chartFunction (i : Fin (n+1)) (K : Body (n+1)) (x : Space n) : ℝ := h K (chartVector i x)

theorem inner_chartVector (i : Fin (n+1)) (x : Space n) (z : Space (n+1)) :
    ⟪chartVector i x,z⟫ = ⟪x,dropCoordinate i z⟫ - z i := by
  simp [chartVector,inner_sub_left,inner_insertZero,EuclideanSpace.inner_single_left]

theorem convexOn_chartFunction (i : Fin (n+1)) (K : Body (n+1)) :
    ConvexOn ℝ univ (chartFunction i K) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb e
  obtain ⟨z,hz⟩ := exposedFace_nonempty K (chartVector i (a • x+b • y))
  have left := mul_le_mul_of_nonneg_left (le_support K (innerSL ℝ (chartVector i x)) hz.1) ha
  have right := mul_le_mul_of_nonneg_left (le_support K (innerSL ℝ (chartVector i y)) hz.1) hb
  change a * ⟪chartVector i x,z⟫ ≤ a * chartFunction i K x at left
  change b * ⟪chartVector i y,z⟫ ≤ b * chartFunction i K y at right
  change h K (chartVector i _) ≤ a*chartFunction i K x+b*chartFunction i K y
  rw [← hz.2,inner_chartVector,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  rw [inner_chartVector] at left right
  linarith only [left,right,congrArg (fun t : ℝ => t*z i) e]

theorem chartVector_scaled (i : Fin (n+1)) {w : Space (n+1)} (hw : w i < 0) :
    (-w i) • chartVector i ((-w i)⁻¹ • dropCoordinate i w) = w := by
  ext j
  rcases eq_or_ne j i with rfl | hne
  · simp [chartVector,insertZero]
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hne
    simp [chartVector,insertZero,dropCoordinate,Fin.succAbove_ne,PiLp.smul_apply,
      smul_eq_mul,← mul_assoc,hw.ne]

private theorem support_convexity_bound (K : Body (n+1)) (v u : Space (n+1)) {t : ℝ} (ht : 0 ≤ t) :
    h K (v+t • u) ≤ h K v+t*h K u := by
  apply (support_le K _).mpr
  intro y hy
  change ⟪v+t • u,y⟫ ≤ _
  rw [inner_add_left,real_inner_smul_left]
  exact add_le_add (le_support K (innerSL ℝ v) hy)
    (mul_le_mul_of_nonneg_left (le_support K (innerSL ℝ u) hy) ht)

/-- The subgradient at a chart point is exactly the projection of its exposed
face. To recover membership in the original body from chart inequalities, add a
large multiple of the contact normal to a candidate separating normal. -/
theorem subgrad_chartFunction_iff (i : Fin (n+1)) (K : Body (n+1)) (x p : Space n) :
    innerSL ℝ p ∈ subgradOn univ (chartFunction i K) x ↔
      p ∈ dropCoordinate i '' exposedFace K (chartVector i x) := by
  constructor
  · intro hp
    let t₀ := ⟪x,p⟫ - chartFunction i K x
    let z : Space (n+1) := insertZero i p + PiLp.single 2 i t₀
    have hz : dropCoordinate i z = p := by
      ext k
      simp [z,dropCoordinate,insertZero,Fin.succAbove_ne]
    have hi : z i = t₀ := by simp [z,insertZero]
    have active : ⟪chartVector i x,z⟫ = h K (chartVector i x) := by
      rw [inner_chartVector,hz,hi]
      simp [t₀,chartFunction]
    have lower (q : Space n) : ⟪chartVector i q,z⟫ ≤ h K (chartVector i q) := by
      have hh := hp q trivial
      change chartFunction i K x+⟪p,q-x⟫ ≤ chartFunction i K q at hh
      rw [inner_sub_right,real_inner_comm q p,real_inner_comm x p] at hh
      rw [inner_chartVector,hz,hi]
      dsimp [t₀,chartFunction] at hh ⊢
      linarith
    have negHalf {w : Space (n+1)} (hw : w i < 0) : ⟪w,z⟫ ≤ h K w := by
      have pos := neg_pos.mpr hw
      calc
        ⟪w,z⟫ = (-w i) * ⟪chartVector i ((-w i)⁻¹ • dropCoordinate i w),z⟫ := by
          rw [← real_inner_smul_left,chartVector_scaled i hw]
        _ ≤ (-w i) * h K (chartVector i ((-w i)⁻¹ • dropCoordinate i w)) :=
          mul_le_mul_of_nonneg_left (lower _) pos.le
        _ = h K w := by rw [← h_smul_normal K _ pos.le,chartVector_scaled i hw]
    refine ⟨z,⟨(mem_iff_le_support K z).mpr ?_,active⟩,hz⟩
    intro f
    let v := (InnerProductSpace.toDual ℝ (Space (n+1))).symm f
    have hv : innerSL ℝ v = f := ContinuousLinearMap.ext fun y =>
      InnerProductSpace.toDual_symm_apply (x := y) (y := f)
    let t := |v i| + 1
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hw : (v+t • chartVector i x) i < 0 := by
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,chartVector,PiLp.sub_apply]
      simp [insertZero,t]
      <;> linarith [le_abs_self (v i)]
    have hh := (negHalf hw).trans (support_convexity_bound K v _ ht)
    rw [inner_add_left,real_inner_smul_left,active] at hh
    rw [← hv]
    exact le_of_add_le_add_right hh
  · rintro ⟨z,hz,rfl⟩ q _
    have hq := le_support K (innerSL ℝ (chartVector i q)) hz.1
    change ⟪chartVector i q,z⟫ ≤ h K (chartVector i q) at hq
    change h K (chartVector i x)+⟪dropCoordinate i z,q-x⟫ ≤ h K (chartVector i q)
    rw [← hz.2,inner_chartVector,inner_sub_right,real_inner_comm q (dropCoordinate i z),
      real_inner_comm x (dropCoordinate i z)]
    rw [inner_chartVector] at hq
    linarith

end AFEquality.Extrusion
