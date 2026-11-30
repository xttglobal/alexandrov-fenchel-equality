/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthGeometry

/-! The strip window in the coordinates of a page.
The plane y = u*x is coordinatized by (s,x), so relative interior
in this plane is ordinary interior of the planar coordinate set. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric
open scoped Topology

/-- The open part of the triangle between a segment on x=0 and a tip
at positive x lies in the interior of every convex set containing
the three vertices. -/
theorem gap_triangle_interior {C : Set (ℝ × ℝ)} (cv : Convex ℝ C)
    {l r q Y s x : ℝ} (left : (l,0) ∈ C) (right : (r,0) ∈ C) (tip : (q,Y) ∈ C)
    (pos : 0 < x/Y) (small : x/Y < 1)
    (lo : (1-x/Y)*l+(x/Y)*q < s) (hi : s < (1-x/Y)*r+(x/Y)*q) :
    (s,x) ∈ interior C := by
  let W : Set (ℝ × ℝ) := {p | (0 < p.2/Y ∧ p.2/Y < 1) ∧
    ((1-p.2/Y)*l+(p.2/Y)*q < p.1 ∧ p.1 < (1-p.2/Y)*r+(p.2/Y)*q)}
  have op : IsOpen W := by
    have c : Continuous (fun p : ℝ × ℝ => p.2/Y) := by fun_prop
    have bot (v : ℝ) : Continuous (fun p : ℝ × ℝ => (1-p.2/Y)*v+(p.2/Y)*q) := by fun_prop
    exact ((isOpen_lt continuous_const c).inter (isOpen_lt c continuous_const)).inter
      ((isOpen_lt (bot l) continuous_fst).inter (isOpen_lt continuous_fst (bot r)))
  have inc : W ⊆ C := by
    rintro ⟨a,b⟩ ⟨⟨bp,b1⟩,low,high⟩
    let k := b/Y
    change 0 < k at bp
    change k < 1 at b1
    change (1-k)*l+k*q < a at low
    change a < (1-k)*r+k*q at high
    have rem : 0 < 1-k := sub_pos.mpr b1
    let w := (a-k*q)/(1-k)
    have wl : l < w := (lt_div_iff₀ rem).mpr (by nlinarith only [low])
    have wr : w < r := (div_lt_iff₀ rem).mpr (by nlinarith only [high])
    have lr : 0 < r-l := sub_pos.mpr (wl.trans wr)
    let t := (w-l)/(r-l)
    have tp : 0 ≤ t := div_nonneg (sub_nonneg.mpr wl.le) lr.le
    have t1 : t ≤ 1 := (div_le_one lr).mpr (by linarith)
    have foot := cv left right (sub_nonneg.mpr t1) tp (show 1-t+t=1 by ring)
    have eqFoot : (1-t) • (l,(0:ℝ))+t • (r,0) = (w,0) := by
      ext <;> dsimp [t] <;> field_simp [lr.ne'] <;> ring
    rw [eqFoot] at foot
    have point := cv foot tip rem.le bp.le (show 1-k+k=1 by ring)
    have nz : Y ≠ 0 := fun zero => by simp [k,zero] at bp
    have mult : k*Y=b := div_mul_cancel₀ _ nz
    have eqPoint : (1-k) • (w,(0:ℝ))+k • (q,Y) = (a,b) := by
      ext
      · change (1-k)*w+k*q=a
        dsimp [w]
        field_simp [rem.ne']
        ring
      · change (1-k)*0+k*Y=b
        simpa using mult
    rwa [eqPoint] at point
  exact interior_maximal inc op (show (s,x) ∈ W from ⟨⟨pos,small⟩,lo,hi⟩)

/-- The quantitative window is uniform in s up to r/2 on either side
of the near endpoint. Its height may depend on the gap. -/
theorem gap_strip_window {C : Set (ℝ × ℝ)} (cv : Convex ℝ C)
    {z r q Y : ℝ} (radius : 0 < r) (pos : 0 < Y) (shift : |q-z| ≤ r/8)
    (left : (z-r,0) ∈ C) (right : (z+r,0) ∈ C) (tip : (q,Y) ∈ C)
    {s x : ℝ} (window : |s-z| ≤ r/2) (height : x ∈ Ioo 0 (4*Y/9)) :
    (s,x) ∈ interior C := by
  let k := x/Y
  have kp : 0 < k := div_pos height.1 pos
  have kbound : k < 4/9 := (div_lt_iff₀ pos).mpr (by linarith [height.2])
  obtain ⟨w1,w2⟩ := abs_le.mp window
  obtain ⟨q1,q2⟩ := abs_le.mp shift
  apply gap_triangle_interior cv left right tip kp (by change k < 1; linarith)
  · change (1-k)*(z-r)+k*q < s
    nlinarith only [w1,mul_le_mul_of_nonneg_left q2 kp.le,
      mul_lt_mul_of_pos_right kbound radius]
  · change s < (1-k)*(z+r)+k*q
    nlinarith only [w2,mul_le_mul_of_nonneg_left q1 kp.le,
      mul_lt_mul_of_pos_right kbound radius]

/-- The strip incidence on the planar strip yields the two window
clauses used by the page theorem, using only the two near-edge endpoints
and the far tip of the gap. -/
theorem gap_page_incidence_of_convex_strip {M : Set GapPartnerLine}
    {E N : Set (Space 3)} {a b : Space 3 → ℝ} {C : Set (ℝ × ℝ)}
    {z u h r q Y : ℝ} (zh : z ∈ Ioo (-h) h) (scale : h ≤ r/5)
    (radius : 0 < r) (pos : 0 < Y) (shift : |q-z| ≤ r/8) (cv : Convex ℝ C)
    (left : (z-r,0) ∈ C) (right : (z+r,0) ∈ C) (tip : (q,Y) ∈ C)
    (sameKind : ∀ L ∈ M, ∀ x, (L.axis x,x) ∈ interior C → L.heightAt x = u*x → L.heightSlope = u)
    (otherKind : ∀ p ∈ E ∩ N, ∀ s x, (s,x) ∈ interior C → gapAxialPoint a b p s ≠ xyz s x (u*x)) :
    ∃ μ > 0, gapStripIncidence M h u μ ∧
      ∀ p ∈ E ∩ N, ∀ s ∈ Ioo (-h) h, ∀ x ∈ Ioo 0 μ, gapAxialPoint a b p s ≠ xyz s x (u*x) := by
  have box {s x} (hs : s ∈ Ioo (-h) h) (hx : x ∈ Ioo 0 (4*Y/9)) : (s,x) ∈ interior C := by
    apply gap_strip_window cv radius pos shift left right tip _ hx
    exact abs_le.mpr ⟨by linarith [zh.1,zh.2,hs.1],by linarith [zh.1,hs.2]⟩
  exact ⟨4*Y/9,by positivity,fun L mem x hx hs eq => sameKind L mem x (box hs hx) eq,
    fun p hp s hs x hx => otherKind p hp s x (box hs hx)⟩

end AFEquality.Parabolic
