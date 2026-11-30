/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SharedLowChords

/-! Length of a side on which the two ruling families are both affine,
used to close the boundary of the wall. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter
open scoped Topology

theorem norm_le_abs_coords (z : Space 3) : ‖z‖ ≤ |z 0|+|z 1|+|z 2| := by
  let v (j : Fin 3) := z j • EuclideanSpace.single j (1 : ℝ)
  have sum : z=v 0+v 1+v 2 := by
    change z=xyz (z 0) (z 1) (z 2)
    ext j; fin_cases j <;> simp
  have entry (j) : ‖v j‖=|z j| := by simp [v,norm_smul,Real.norm_eq_abs]
  calc ‖z‖ = ‖v 0+v 1+v 2‖ := congrArg norm sum
       _ ≤ ‖v 0+v 1‖+‖v 2‖ := norm_add_le ..
       _ ≤ ‖v 0‖+‖v 1‖+‖v 2‖ := add_le_add_left (norm_add_le ..) _
       _ = _ := by simp only [entry]

theorem common_side_length {Ω N : Set (Space 3)} (inc : N ⊆ Ω) {f u : Space 3 → ℝ}
    (fc : ConvexOn ℝ Ω f) (uc : ConvexOn ℝ Ω u) (aff : affineOnDoubleRulings N f)
    (flat : doubleRulingFlats N f)
    (odd : ∀ s : ℝ, ∃ a b : ℝ, ∀ t, gridPoint s t ∈ N → u (gridPoint s t)=a*t+b)
    (uflat : ∀ z ∈ N, height z=0 → ∀ d : Space 3,
      (∀ᶠ t : ℝ in 𝓝 0, u (z+t • d)+u (z-t • d)=2*u z) → d 0=0)
    {L h : ℝ} (hL : 0 < L) (cap : L ≤ 1)
    (patch : ∀ t ∈ Icc (-L) L, ∀ s ∈ Icc (-L) L, gridPoint s t ∈ N)
    {x y : Space 3} (xs : |x 0| ≤ L/2) (ys : |y 0| ≤ L/2)
    (xt : |x 1| ≤ L/2) (yt : |y 1| ≤ L/2)
    (xh : |height x| ≤ h) (yh : |height y| ≤ h)
    {p q : Space 3 →L[ℝ] ℝ} (xf : x ∈ contactSet Ω f p) (yf : y ∈ contactSet Ω f p)
    (xu : x ∈ contactSet Ω u q) (yu : y ∈ contactSet Ω u q) :
    dist y x ≤ 98*h/L := by
  have between {a b : ℝ} (ha : |a| ≤ L/2) (hb : |b| ≤ L/2) : uIcc a b ⊆ Icc (-L) L :=
    uIcc_subset_Icc (abs_le.mp (ha.trans (by linarith))) (abs_le.mp (hb.trans (by linarith)))
  have t := double_contact_segment_width fc inc aff flat xf yf hL xs ys xh yh
    (fun t ht => patch t (between xt yt ht))
  let e := swapHorizontal
  obtain ⟨oa,ofl⟩ := swap_odd_rulings odd uflat
  have rc : ConvexOn ℝ (e ⁻¹' Ω) (u ∘ e) := uc.comp_affineMap e.toLinearEquiv.toAffineMap
  have opatch (t) (ht : t ∈ uIcc ((e x) 1) ((e y) 1)) (s) (hs : s ∈ Icc (-L) L) : gridPoint s t ∈ e ⁻¹' N := by
    change swapHorizontal (gridPoint s t) ∈ N
    rw [swap_gridPoint]; exact patch s hs t (between xs ys ht)
  have s : |y 0-x 0| ≤ 32*h/L := double_contact_segment_width rc (preimage_mono inc) oa ofl
    (swap_chart_contact xu) (swap_chart_contact yu) hL xt yt (by rwa [swap_height]) (by rwa [swap_height]) opatch
  have hn := (abs_nonneg _).trans xh
  have prod {a b : ℝ} (ha : |a| ≤ L/2) (hb : |b| ≤ 32*h/L) : |a*b| ≤ 16*h := by
    rw [abs_mul]
    apply (mul_le_mul ha hb (abs_nonneg b) (by positivity : 0 ≤ L/2)).trans_eq
    field_simp; ring
  have vert : |y 2-x 2| ≤ 34*h := by
    have eq : y 2-x 2=height y-height x+y 0*(y 1-x 1)+x 1*(y 0-x 0) := by unfold height; ring
    have tri := abs_add_le (height y-height x+y 0*(y 1-x 1)) (x 1*(y 0-x 0))
    rw [← eq] at tri
    linarith only [tri,abs_add_le (height y-height x) (y 0*(y 1-x 1)),abs_sub (height y) (height x),
      yh,xh,prod ys t,prod xt s]
  have norm := norm_le_abs_coords (y-x)
  change ‖y-x‖ ≤ |y 0-x 0|+|y 1-x 1|+|y 2-x 2| at norm
  rw [dist_eq_norm,le_div_iff₀ hL]
  have low : ‖y-x‖*L ≤ (32*h/L+32*h/L+34*h)*L := mul_le_mul_of_nonneg_right
    (by linarith only [norm,s,t,vert]) hL.le
  have cancel : (32*h/L+32*h/L+34*h)*L=64*h+34*h*L := by field_simp; ring
  linarith only [low,cancel,mul_le_mul_of_nonneg_left cap hn]

end AFEquality.Parabolic
