/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallEdgeTensor
import Mathlib.Analysis.Convex.Jensen

/-! A finite, local estimate for a convex function on a two-sided affine
chord. Second differences on the left use a fixed direction. All comparison
directions on the right are coordinate axes. -/

noncomputable section
namespace AFEquality.ChordHessianKernel
open Set WallEdge

def second (f : E → ℝ) [AddGroup E] (x v : E) := f (x+v) + f (x-v) - 2*f x

theorem second_even [AddCommGroup E] (f : E → ℝ) (x v : E) :
    second f x (-v) = second f x v := by simp [second,sub_eq_add_neg,add_comm]

theorem second_convex [AddCommGroup E] [Module ℝ E] {f : E → ℝ}
    (cv : ConvexOn ℝ univ f) (x : E) : ConvexOn ℝ univ (second f x) := by
  refine ⟨convex_univ,?_⟩
  intro v _ w _ a b ha hb hab
  have e : a • x+b • x=x := by rw [← add_smul,hab,one_smul]
  have add := cv.2 (x := x+v) (y := x+w) (mem_univ _) (mem_univ _) ha hb hab
  have sub := cv.2 (x := x-v) (y := x-w) (mem_univ _) (mem_univ _) ha hb hab
  rw [smul_add,smul_add,add_add_add_comm,e] at add
  rw [smul_sub,smul_sub,sub_add_sub_comm,e] at sub
  simp only [second,smul_eq_mul] at *
  nlinarith only [add,sub,congrArg (fun t : ℝ => t*(2*f x)) hab]

theorem second_nonneg [AddCommGroup E] [Module ℝ E] {f : E → ℝ}
    (cv : ConvexOn ℝ univ f) (x v : E) : 0 ≤ second f x v := by
  have h := (second_convex cv x).2 (x := v) (y := -v) (mem_univ _) (mem_univ _)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_neg,add_neg_cancel,second_even,smul_eq_mul] at h
  simp [second] at h ⊢
  linarith

private theorem axial [AddCommGroup E] [Module ℝ E] {f : E → ℝ}
    (cv : ConvexOn ℝ univ f) (x v : E) {s r : ℝ} (hr : 0<r) (hs : |s| ≤ r) :
    second f x (s • v) ≤ second f x (r • v) := by
  let a := (r+s)/(2*r)
  let b := (r-s)/(2*r)
  have ha : 0 ≤ a := div_nonneg (by linarith [(abs_le.mp hs).1]) (by positivity)
  have hb : 0 ≤ b := div_nonneg (by linarith [(abs_le.mp hs).2]) (by positivity)
  have hab : a+b=1 := by dsimp [a,b]; field_simp; ring
  have hs' : a*r-b*r=s := by dsimp [a,b]; field_simp; ring
  have h := (second_convex cv x).2 (x := r • v) (y := -(r • v)) (mem_univ _) (mem_univ _) ha hb hab
  rw [smul_neg,← sub_eq_add_neg,smul_smul,smul_smul,← sub_smul,hs',second_even,← add_smul,hab,one_smul] at h
  exact h

/-- In a ball where each coordinate of the difference between the
chord direction and v is bounded by ε, the distributional comparison
involves fixed translations of size 6 ε t only. -/
theorem frozen_second_le {f : Space 3 → ℝ} (cv : ConvexOn ℝ univ f)
    (x v d : Space 3) {t ε : ℝ} (ht : 0 < t) (he : 0 < ε)
    (osc : ∀ i, |v i-d i| ≤ ε) (flat : second f x ((2*t) • d) = 0) :
    second f x (t • v) ≤
      (1/6:ℝ) * ∑ i : Fin 3, second f x ((6*ε*t) • axis i) := by
  let z := (2*t) • (v-d)
  let q := second f x
  have cq := second_convex cv x
  have h := cq.2 (x := (2*t) • d) (y := z) (mem_univ _) (mem_univ _)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rw [show (1/2:ℝ) • ((2*t) • d)+(1/2:ℝ) • z=t • v by dsimp [z]; module,flat] at h
  have hj := cq.map_sum_le (t := Finset.univ) (w := fun _ : Fin 3 => (1/3:ℝ))
    (fun _ _ => by norm_num) (by norm_num) (p := fun i => (3*z i) • axis i)
    (fun _ _ => mem_univ _)
  have rep : ∑ i : Fin 3, (1/3:ℝ) • ((3*z i) • axis i) = z := by
    simpa [smul_smul,axis,← mul_assoc] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr z
  rw [rep] at hj
  have coord (i : Fin 3) : |3*z i| ≤ 6*ε*t := by
    change |3*((2*t)*(v i-d i))| ≤ _
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*t),abs_of_pos (by norm_num : (0:ℝ)<3)]
    nlinarith only [mul_le_mul_of_nonneg_left (osc i) (le_of_lt ht)]
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun i _ =>
    axial cv x (axis i) (by positivity : 0<6*ε*t) (coord i))
  simp only [smul_eq_mul,← Finset.mul_sum] at hj h
  linarith

end AFEquality.ChordHessianKernel
