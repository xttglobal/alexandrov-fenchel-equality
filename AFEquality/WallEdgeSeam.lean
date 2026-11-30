/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallEdgeExtension

/-! The extreme supporting planes of a convex function on an affine seam. -/

noncomputable section
namespace AFEquality.WallEdge
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Any supporting slope on an affine hyperplane section agrees with its
affine differential on tangent vectors. The section need only be open
relative to that hyperplane. -/
theorem tangent_slope_on_seam {O : Set E} (op : IsOpen O) {u : E → ℝ}
    (n a : E →L[ℝ] ℝ) (b : ℝ) (aff : ∀ x ∈ O, n x=0 → u x=a x+b)
    {x : E} (hx : x ∈ O) (zero : n x=0) {p : E →L[ℝ] ℝ} (hp : p ∈ subgradOn O u x)
    (w : E) (hw : n w=0) : p w=a w := by
  let l (t : ℝ) := x+t • w
  have near : ∀ᶠ t : ℝ in 𝓝 0, l t ∈ O := by
    have cont : Continuous l := by dsimp [l]; fun_prop
    exact cont.continuousAt (x := 0) (op.mem_nhds (by simpa [l] using hx))
  have both : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t ∧ l t ∈ O ∧ l (-t) ∈ O := by
    have nt : Tendsto Neg.neg (𝓝 (0:ℝ)) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
    have neg : ∀ᶠ t : ℝ in 𝓝 0, l (-t) ∈ O := nt near
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),near.filter_mono nhdsWithin_le_nhds,
      neg.filter_mono nhdsWithin_le_nhds] with t ht hm hn using ⟨ht,hm,hn⟩
  obtain ⟨t,ht,up,dn⟩ := both.exists
  have le (s : ℝ) (dom : l s ∈ O) := hp (l s) dom
  have normal (s : ℝ) : n (l s)=0 := by simp [l,zero,hw]
  have hi := le t up
  have lo := le (-t) dn
  rw [aff _ up (normal _),aff _ hx zero] at hi
  rw [aff _ dn (normal _),aff _ hx zero] at lo
  simp only [l,map_add,map_smul,smul_eq_mul,add_sub_cancel_left] at hi lo
  apply (mul_right_injective₀ ht.ne')
  linarith only [hi,lo]

/-- Every point of the seam has the same full subgradient set. -/
theorem same_slopes_on_seam {O : Set E} (op : IsOpen O) {u : E → ℝ}
    (n a : E →L[ℝ] ℝ) (b : ℝ) (aff : ∀ x ∈ O, n x=0 → u x=a x+b)
    {x y : E} (hx : x ∈ O) (nx : n x=0) (hy : y ∈ O) (ny : n y=0) :
    subgradOn O u x = subgradOn O u y := by
  have sub {z z' : E} (hz : z ∈ O) (nz : n z=0) (hy' : z' ∈ O) (ny' : n z'=0) :
      subgradOn O u z ⊆ subgradOn O u z' := by
    intro p hp w hw
    have tang := tangent_slope_on_seam op n a b aff hz nz hp (z'-z) (by simp [map_sub,nz,ny'])
    have lower := hp w hw
    rw [aff z hz nz] at lower
    rw [aff z' hy' ny']
    simp only [map_sub] at *
    linarith only [tang,lower]
  exact Subset.antisymm (sub hx nx hy ny) (sub hy ny hx nx)

/-- A single maximally tilted supporting plane attains the upper normal
derivative on the whole seam. Its intercept is fixed at the basepoint. -/
theorem exists_extreme_on_seam {k : ℕ} {O : Set (Space k)} (op : IsOpen O)
    {u : Space k → ℝ} (cv : ConvexOn ℝ O u) (n a : Space k →L[ℝ] ℝ) (b : ℝ)
    (aff : ∀ x ∈ O, n x=0 → u x=a x+b) {x : Space k} (hx : x ∈ O) (nx : n x=0)
    (v : Space k) :
    ∃ p : Space k →L[ℝ] ℝ, ∃ B : ℝ, (∀ y ∈ O, p y+B ≤ u y) ∧
      (∀ y ∈ O, n y=0 → u y=p y+B) ∧
      ∀ y ∈ O, n y=0 → ∀ q ∈ subgradOn O u y, q v ≤ p v := by
  have cp := Separator.subgradOn_compact_at op cv hx
  have ct : Continuous (fun p : Space k →L[ℝ] ℝ => p v) := continuous_id.clm_apply continuous_const
  obtain ⟨p,hp,maximal⟩ := cp.exists_isMaxOn (subgradOn_nonempty op cv hx) ct.continuousOn
  refine ⟨p,u x-p x,?_,?_,?_⟩
  · intro y hy
    have h := hp y hy
    rw [map_sub] at h
    linarith
  · intro y hy ny
    have h := tangent_slope_on_seam op n a b aff hx nx hp (y-x) (by simp [map_sub,nx,ny])
    rw [map_sub,map_sub] at h
    rw [aff y hy ny,aff x hx nx]
    linarith
  · intro y hy ny q hq
    exact maximal ((same_slopes_on_seam op n a b aff hy ny hx nx) ▸ hq)

end AFEquality.WallEdge
