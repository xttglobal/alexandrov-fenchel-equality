/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallEdgeHinge
import Mathlib.Topology.Order.IntermediateValue

/-! One-sided convex extension across a common affine edge. -/

noncomputable section
namespace AFEquality.WallEdge
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Continue the upper half of a convex function affinely across its
zero-height edge, using any supporting affine function that agrees there. -/
def extendHalf (n p : E →L[ℝ] ℝ) (b : ℝ) (u : E → ℝ) (x : E) :=
  if 0 < n x then u x else p x+b

theorem convexOn_extendHalf {Ω : Set E} (op : IsOpen Ω) {u : E → ℝ} (cv : ConvexOn ℝ Ω u)
    (n p : E →L[ℝ] ℝ) (b : ℝ) (minor : ∀ y ∈ Ω, p y+b ≤ u y)
    (edge : ∀ y ∈ Ω, n y=0 → u y=p y+b) : ConvexOn ℝ Ω (extendHalf n p b u) := by
  let F := extendHalf n p b u
  have below (y) (hy : y ∈ Ω) : p y+b ≤ F y := by
    by_cases h : 0 < n y <;> simp [F,extendHalf,h,minor y hy]
  have sup (x) (hx : x ∈ Ω) : (subgradOn Ω F x).Nonempty := by
    by_cases above : 0 < n x
    · obtain ⟨q,hq⟩ := subgradOn_nonempty op cv hx
      refine ⟨q,?_⟩
      intro y hy
      change F x+q (y-x) ≤ F y
      rw [show F x=u x by simp [F,extendHalf,above]]
      by_cases yup : 0 < n y
      · simpa [F,extendHalf,yup] using hq y hy
      · rw [show F y=p y+b by simp [F,extendHalf,yup]]
        rcases lt_or_eq_of_le (not_lt.mp yup) with yn|yn
        · let s := n x/(n x-n y)
          have den : 0 < n x-n y := by linarith
          have sp : 0 < s := div_pos above den
          have sl : s ≤ 1 := (div_le_one den).mpr (by linarith)
          let z := (1-s) • x+s • y
          have zm := cv.1 hx hy (sub_nonneg.mpr sl) sp.le (show 1-s+s=1 by ring)
          have zn : n z=0 := by simp [z,s]; field_simp; ring
          have bound := hq z zm
          rw [edge z zm zn] at bound
          have qz : q (z-x) = s*q (y-x) := by simp [z]; ring
          rw [qz] at bound
          have inter := mul_le_mul_of_nonneg_left (minor x hx) (sub_nonneg.mpr sl)
          simp only [z,map_add,map_smul,smul_eq_mul] at bound
          apply (mul_le_mul_iff_of_pos_left sp).mp
          nlinarith only [bound,inter]
        · simpa [edge y hy yn] using hq y hy
    · refine ⟨p,?_⟩
      intro y hy
      simpa [F,extendHalf,above,map_sub] using
        (show p x+b+p (y-x) ≤ F y from by rw [map_sub]; linarith only [below y hy])
  refine ⟨cv.1,?_⟩
  intro x hx y hy s t hs ht sum
  let z := s • x+t • y
  obtain ⟨q,hq⟩ := sup z (cv.1 hx hy hs ht sum)
  have l := mul_le_mul_of_nonneg_left (hq x hx) hs
  have r := mul_le_mul_of_nonneg_left (hq y hy) ht
  simp only [map_sub] at l r
  change F z ≤ s*F x+t*F y
  nlinarith only [l,r,congrArg (fun a : ℝ => a*F z) sum,
    congrArg (fun a : ℝ => a*q z) sum,show q z=s*q x+t*q y by simp [z]]

/-- On the seam of the one-sided extension all supporting slopes of the
extension also support the original convex function. The affine lower half
then bounds their normal components from below. Choosing its maximal
original normal slope fixes the extension's normal component exactly. -/
theorem extendHalf_normal_eq {Ω : Set E} (op : IsOpen Ω) {u : E → ℝ}
    (n p : E →L[ℝ] ℝ) (b : ℝ) (minor : ∀ y ∈ Ω, p y+b ≤ u y)
    {x : E} (hx : x ∈ Ω) (seam : n x=0) (touch : u x=p x+b)
    {v : E} (unit : n v=1) (maximal : ∀ q ∈ subgradOn Ω u x, q v ≤ p v)
    {q : E →L[ℝ] ℝ} (hq : q ∈ subgradOn Ω (extendHalf n p b u) x) :
    q ∈ subgradOn Ω u x ∧ q v=p v := by
  have sub : q ∈ subgradOn Ω u x := by
    intro y hy
    have h := hq y hy
    simp only [extendHalf,seam,lt_irrefl,if_false,← touch] at h
    by_cases yup : 0 < n y
    · simpa [yup] using h
    · exact (by simpa [yup] using h : u x+q (y-x) ≤ p y+b).trans (minor y hy)
  refine ⟨sub,le_antisymm (maximal q sub) ?_⟩
  have near : ∀ᶠ t : ℝ in 𝓝 0, x-t • v ∈ Ω := by
    have c : Continuous (fun t : ℝ => x-t • v) := by fun_prop
    exact c.continuousAt (x := 0) (op.mem_nhds (by simpa using hx))
  have good : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ x-t • v ∈ Ω := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),near.filter_mono nhdsWithin_le_nhds] with t ht hm using ⟨ht,hm⟩
  obtain ⟨t,ht,mem⟩ := good.exists
  have h := hq _ mem
  have neg : ¬ 0 < n (x-t • v) := by simp [map_sub,seam,unit,ht.le]
  simp only [extendHalf,seam,lt_irrefl,if_false,neg] at h
  simp only [map_sub,map_smul,smul_eq_mul] at h
  apply (mul_le_mul_iff_of_pos_left ht).mp
  linarith only [h]

/-- At each point of the seam the upper extension with the highest
supporting slope has precisely that slope. This identifies its full
subgradient fiber on the seam with the fiber of an affine function. -/
theorem extendHalf_subgrad_singleton {Ω : Set E} (op : IsOpen Ω) {u : E → ℝ}
    (n p : E →L[ℝ] ℝ) (b : ℝ) (minor : ∀ y ∈ Ω, p y+b ≤ u y)
    {x : E} (hx : x ∈ Ω) (seam : n x=0) (touch : u x=p x+b)
    {v : E} (unit : n v=1) (maximal : ∀ q ∈ subgradOn Ω u x, q v ≤ p v) :
    subgradOn Ω (extendHalf n p b u) x = {p} := by
  ext q
  constructor
  · intro hq
    have normal := (extendHalf_normal_eq op n p b minor hx seam touch unit maximal hq).2
    have lower (w : E) (hw : n w < 0) : q w ≤ p w := by
      have near : ∀ᶠ t : ℝ in 𝓝 0, x+t • w ∈ Ω := by
        have c : Continuous (fun t : ℝ => x+t • w) := by fun_prop
        exact c.continuousAt (x := 0) (op.mem_nhds (by simpa using hx))
      have good : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ x+t • w ∈ Ω := by
        filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),near.filter_mono nhdsWithin_le_nhds] with t ht hm using ⟨ht,hm⟩
      obtain ⟨t,ht,mem⟩ := good.exists
      have yn : ¬ 0 < n (x+t • w) := by
        simp only [map_add,seam,zero_add,map_smul,smul_eq_mul]
        exact (mul_neg_of_pos_of_neg ht hw).le.not_gt
      have bound := hq _ mem
      simp only [extendHalf,seam,lt_irrefl,yn,if_false] at bound
      simp only [add_sub_cancel_left,map_smul,map_add,smul_eq_mul] at bound
      exact (mul_le_mul_iff_of_pos_left ht).mp (by linarith only [bound])
    apply mem_singleton_iff.mpr
    ext w
    let c := |n w|+1
    have minus := lower (w-c • v) (by simp [c,map_sub,unit]; linarith [le_abs_self (n w)])
    have plus := lower (-w-c • v) (by simp [c,map_sub,unit]; linarith [neg_abs_le (n w)])
    simp only [map_sub,map_neg,map_smul,smul_eq_mul,normal] at minus plus
    linarith
  · intro mem
    have eq : q = p := mem
    subst q
    intro y hy
    change extendHalf n p b u x+p (y-x) ≤ extendHalf n p b u y
    simp only [extendHalf,seam,lt_irrefl,if_false,map_sub]
    split_ifs <;> linarith only [minor y hy]

end AFEquality.WallEdge
