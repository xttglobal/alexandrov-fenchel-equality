/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ParabolicTilt

/-! The polynomial identity for the strip quadrics. Agreement of a
quadratic with zero on any open rectangle of the ruled graph already
determines it as a scalar multiple of the graph equation. -/

noncomputable section
namespace AFEquality.Parabolic
open Set

def affineQuadratic (c : Fin 10 → ℝ) (x : Space 3) :=
  c 0 + c 1*x 0 + c 2*x 1 + c 3*x 2 + c 4*(x 0)^2 + c 5*x 0*x 1 +
    c 6*x 0*x 2 + c 7*(x 1)^2 + c 8*x 1*x 2 + c 9*(x 2)^2

def verticalCoefficient (c : Fin 10 → ℝ) (s t : ℝ) := c 3 + c 6*s + c 8*t + 2*c 9*s*t

theorem vertical_quadratic_expansion (c : Fin 10 → ℝ) (s t z : ℝ) :
    affineQuadratic c (xyz s t (s*t+z)) = affineQuadratic c (gridPoint s t) +
      z*verticalCoefficient c s t + z^2*c 9 := by
  simp only [affineQuadratic,verticalCoefficient,gridPoint,xyz_first,xyz_second,xyz_third]
  ring

/-- Quantitative uniqueness and height of the graph cut out by a
quadratic whose vertical slope stays positive. The bound works also when
the polynomial is linear in the vertical coordinate. -/
theorem unique_small_vertical_root {A B D H m : ℝ} (hH : 0 < H) (positive : 0 < m)
    (tilt : m ≤ B-2*|D| * H) (small : |A| < m*H) :
    ∃ z ∈ Ioo (-H) H, A+z*B+z^2*D=0 ∧ |z| ≤ |A|/m ∧
      ∀ w ∈ Icc (-H) H, A+w*B+w^2*D=0 → w=z := by
  let f := fun z : ℝ => A+z*B+z^2*D
  have slope {u v : ℝ} (hu : u ∈ Icc (-H) H) (hv : v ∈ Icc (-H) H) (order : u ≤ v) :
      m*(v-u) ≤ f v-f u := by
    have sum : |v+u| ≤ 2*H := (abs_add_le ..).trans (by linarith [abs_le.mpr hu,abs_le.mpr hv])
    have product := mul_le_mul_of_nonneg_right sum (abs_nonneg D)
    have lower := neg_le_abs ((v+u)*D)
    rw [abs_mul] at lower
    have bd : m ≤ B+(v+u)*D := by linarith
    calc m*(v-u) ≤ (B+(v+u)*D)*(v-u) := mul_le_mul_of_nonneg_right bd (sub_nonneg.mpr order)
         _ = _ := by dsimp [f]; ring
  have neg : -H ≤ 0 := neg_nonpos.mpr hH.le
  have edge : -H ≤ H := neg.trans hH.le
  have atZero : (0 : ℝ) ∈ Icc (-H) H := ⟨neg,hH.le⟩
  have lo := slope (left_mem_Icc.mpr edge) atZero neg
  have hi := slope atZero (right_mem_Icc.mpr edge) hH.le
  have center : f 0=A := by simp [f]
  rw [center] at lo hi
  have left : f (-H)<0 := by linarith [le_abs_self A]
  have right : 0<f H := by linarith [neg_le_abs A]
  obtain ⟨z,hz,root⟩ := intermediate_value_Ioo edge (show Continuous f by dsimp [f]; fun_prop).continuousOn
    (show (0:ℝ) ∈ Ioo (f (-H)) (f H) from ⟨left,right⟩)
  have inside : z ∈ Icc (-H) H := ⟨hz.1.le,hz.2.le⟩
  refine ⟨z,hz,root,(le_div_iff₀ positive).mpr ?_,?_⟩
  · rcases le_or_gt 0 z with h | h
    · have up := slope atZero inside h
      rw [root,center] at up
      rw [abs_of_nonneg h]
      linarith [neg_le_abs A]
    · have down := slope inside atZero h.le
      rw [root,center] at down
      rw [abs_of_neg h]
      linarith [le_abs_self A]
  · intro w hw zero
    change f w=0 at zero
    rcases lt_trichotomy w z with lt | eq | gt
    · have H := slope hw inside lt.le
      rw [root,zero,sub_self] at H
      exact False.elim ((not_lt_of_ge H) (mul_pos positive (sub_pos.mpr lt)))
    · exact eq
    · have H := slope inside hw gt.le
      rw [root,zero,sub_self] at H
      exact False.elim ((not_lt_of_ge H) (mul_pos positive (sub_pos.mpr gt)))

private theorem quadratic_three {a b c x y z : ℝ} (xy : x<y) (yz : y<z)
    (X : a*x^2+b*x+c=0) (Y : a*y^2+b*y+c=0) (Z : a*z^2+b*z+c=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have d₁ : (y-x)*(a*(y+x)+b) = 0 := by linear_combination Y-X
  have d₂ : (z-y)*(a*(z+y)+b) = 0 := by linear_combination Z-Y
  have e₁ := (mul_eq_zero.mp d₁).resolve_left (sub_ne_zero.mpr xy.ne')
  have e₂ := (mul_eq_zero.mp d₂).resolve_left (sub_ne_zero.mpr yz.ne')
  have d₃ : a*(z-x)=0 := by linear_combination e₂-e₁
  have e₃ := (mul_eq_zero.mp d₃).resolve_right (sub_ne_zero.mpr (xy.trans yz).ne')
  have eb : b=0 := by simpa [e₃] using e₁
  exact ⟨e₃,eb,by simpa [e₃,eb] using X⟩

theorem quadratic_coefficients_zero_on_open_interval {a b c u v : ℝ} (uv : u<v)
    (zeros : ∀ x ∈ Ioo u v, a*x^2+b*x+c=0) : a=0 ∧ b=0 ∧ c=0 := by
  obtain ⟨y,uy,yv⟩ := exists_between uv
  obtain ⟨x,ux,xy⟩ := exists_between uy
  obtain ⟨z,yz,zv⟩ := exists_between yv
  exact quadratic_three xy yz (zeros x ⟨ux,xy.trans yv⟩) (zeros y ⟨uy,yv⟩) (zeros z ⟨uy.trans yz,zv⟩)

/-- The coefficients of every affine quadratic vanishing on an open
patch of the graph, in ordinary affine monomial coordinates. -/
theorem quadric_coefficients_of_graph_patch {c : Fin 10 → ℝ} {u v l h : ℝ} (uv : u<v) (lh : l<h)
    (flat : ∀ x ∈ Ioo u v, ∀ y ∈ Ioo l h, affineQuadratic c (gridPoint x y)=0) :
    c 0=0 ∧ c 1=0 ∧ c 2=0 ∧ c 3 + c 5=0 ∧ c 4=0 ∧ c 6=0 ∧ c 7=0 ∧ c 8=0 ∧ c 9=0 := by
  have rows (s) (inside : s ∈ Ioo u v) :=
    quadratic_coefficients_zero_on_open_interval (a := c 9*s^2+c 8*s+c 7) (b := c 6*s^2+(c 3+c 5)*s+c 2)
      (c := c 4*s^2+c 1*s+c 0) lh (by
        intro t ht
        have value := flat s inside t ht
        simp only [affineQuadratic,gridPoint,xyz_first,xyz_second,xyz_third] at value
        linear_combination value)
  obtain ⟨c₉,c₈,c₇⟩ := quadratic_coefficients_zero_on_open_interval uv (fun s hs => (rows s hs).1)
  obtain ⟨c₆,c₃₅,c₂⟩ := quadratic_coefficients_zero_on_open_interval uv (fun s hs => (rows s hs).2.1)
  obtain ⟨c₄,c₁,c₀⟩ := quadratic_coefficients_zero_on_open_interval uv (fun s hs => (rows s hs).2.2)
  exact ⟨c₀,c₁,c₂,c₃₅,c₄,c₆,c₇,c₈,c₉⟩

/-- A normalized, nonzero limiting quadric is exactly a nonzero multiple
of the defining height. In particular its vertical derivative never vanishes. -/
theorem quadratic_on_ruled_patch_is_height {c : Fin 10 → ℝ} (ne : c≠0)
    {u v l h : ℝ} (uv : u<v) (lh : l<h)
    (flat : ∀ x ∈ Ioo u v, ∀ y ∈ Ioo l h, affineQuadratic c (gridPoint x y)=0) :
    c 3≠0 ∧ ∀ x, affineQuadratic c x = c 3 * height x := by
  obtain ⟨c₀,c₁,c₂,related,c₄,c₆,c₇,c₈,c₉⟩ := quadric_coefficients_of_graph_patch uv lh flat
  have c₅ : c 5= -(c 3) := by linarith
  constructor
  · intro c₃
    apply ne
    funext i
    change c i=0
    have c₅' : c 5=0 := by rw [c₅,c₃,neg_zero]
    fin_cases i <;> first | exact c₀ | exact c₁ | exact c₂ | exact c₃ | exact c₄ | exact c₅' | exact c₆ | exact c₇ | exact c₈ | exact c₉
  · intro x
    rw [affineQuadratic,height,c₀,c₁,c₂,c₄,c₅,c₆,c₇,c₈,c₉]
    ring

end AFEquality.Parabolic
