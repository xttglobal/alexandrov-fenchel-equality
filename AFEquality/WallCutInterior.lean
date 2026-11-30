/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallCutContact
import AFEquality.CommonFlatPatches

/-! The midpoint contact determines the whole ambient kink fiber at every
interior point of its planar flat. -/

noncomputable section
namespace AFEquality.Extrusion.WallCut
open Set Filter Parabolic WallLeaf
open scoped Topology RealInnerProductSpace

theorem Kink.interior_slopes {W : MixedChartWindow 3} {g : W.Entry} (h : Kink W g)
    {x : Space 2} (hx : x ∈ interior h.flat) :
    {p | innerSL ℝ p ∈ subgradOn W.domain g.val (plane x)} =
      (fun t : ℝ => h.q + t • normal) '' Icc 0 (h.k:ℝ) := by
  have cx : plane x ∈ contactSet W.domain g.val h.mid := (show x ∈ h.flat from interior_subset hx)
  have transfer {a b : Space 2} (ca : plane a ∈ contactSet W.domain g.val h.mid)
      (cb : plane b ∈ contactSet W.domain g.val h.mid) {p : Space 3 →L[ℝ] ℝ}
      (agree : ∀ z, h.mid (plane z) = p (plane z))
      (sa : p ∈ subgradOn W.domain g.val (plane a)) : p ∈ subgradOn W.domain g.val (plane b) := by
    have intercept := contact_intercept cb ca
    intro y hy
    have lower := sa y hy
    rw [map_sub] at lower ⊢
    rw [agree,agree] at intercept
    linarith
  ext p
  constructor
  · intro hp
    let q := innerSL ℝ p
    let l := (h.mid-q).comp plane.toContinuousLinearMap
    have min : IsLocalMin l x := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hx] with z hz
      have cz : plane z ∈ contactSet W.domain g.val h.mid := hz
      have bound := (show q ∈ subgradOn W.domain g.val (plane x) from hp) (plane z) cz.1
      have eq := contact_intercept cz cx
      rw [map_sub] at bound
      change h.mid (plane x)-q (plane x) ≤ h.mid (plane z)-q (plane z)
      linarith
    have zero : l = 0 := min.hasFDerivAt_eq_zero l.hasFDerivAt
    have agree (z : Space 2) : h.mid (plane z) = q (plane z) :=
      sub_eq_zero.mp (congrArg (fun f : Space 2 →L[ℝ] ℝ => f z) zero)
    exact h.slopes ▸ (show p ∈ {p | innerSL ℝ p ∈ subgradOn W.domain g.val (plane h.base)} from
      transfer cx h.middle_contact agree hp)
  · rintro ⟨t,ht,rfl⟩
    apply transfer h.middle_contact cx _ (h.at_base ht)
    intro z
    have orth : ⟪normal,plane z⟫ = 0 := by simp [normal,plane,insertZero,EuclideanSpace.inner_single_left]
    simp [Kink.mid,inner_add_left,real_inner_smul_left,orth]

end AFEquality.Extrusion.WallCut
