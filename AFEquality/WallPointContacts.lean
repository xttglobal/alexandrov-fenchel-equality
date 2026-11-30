/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallPointKink
import AFEquality.BoxWallContacts

/-! The closed middle-slope contact in the envelope ball and the
singleton slope cut of the planar stress describe the same set. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Extrusion Extrusion.WallLeaf
open scoped RealInnerProductSpace

theorem wallPointKink_contact (W : MixedChartWindow 3) (g : W.Entry) (x : Space 3)
    (hx : x ∈ W.domain) (u : Sphere 3) (p : Space 3 →L[ℝ] ℝ) {a h : ℝ}
    (ha : 0<a) (hh : 0<h) (fiber : subgradOn W.domain g.val x =
      (fun t : ℝ => p+t • (a • innerSL ℝ u.val)) '' Icc 0 h) :
    let e := wallPointFrame x u
    let k := wallPointKink W g x hx u p ha hh fiber
    contactSet (frameWindow W e).domain (frameEntry W e g).val k.mid =
      e ⁻¹' contactSet W.domain g.val (wallMiddleSlope p (a • innerSL ℝ u.val) h) := by
  intro e k
  let q := framedSlope e p + (h*a/2) • normal
  have eq : innerSL ℝ (e.linearIsometryEquiv q) = wallMiddleSlope p (a • innerSL ℝ u.val) h := by
    have mid := framedSlope_along_normal x u p a (h/2)
    simpa only [q,wallMiddleSlope,show h*a/2=h/2*a by ring] using mid
  have mk : k.mid = innerSL ℝ q := rfl
  ext y
  change (e y ∈ W.domain ∧ k.mid ∈ subgradOn (frameWindow W e).domain (frameEntry W e g).val y) ↔
    e y ∈ W.domain ∧ wallMiddleSlope p (a • innerSL ℝ u.val) h ∈ subgradOn W.domain g.val (e y)
  rw [mk,← eq]
  exact and_congr_right (fun hy => (wallSlope_transport W e g q y hy).symm)

/-- In the same frame the canonical kink flat, clipped by the ambient closed
ball, is exactly the preimage of the original closed flat. -/
theorem wallPointKink_clipped (W : MixedChartWindow 3) (g : W.Entry) (x : Space 3)
    (hx : x ∈ W.domain) (u : Sphere 3) (p : Space 3 →L[ℝ] ℝ) {a h : ℝ}
    (ha : 0<a) (hh : 0<h) (fiber : subgradOn W.domain g.val x =
      (fun t : ℝ => p+t • (a • innerSL ℝ u.val)) '' Icc 0 h) (r : ℝ) :
    let e := wallPointFrame x u
    let k := wallPointKink W g x hx u p ha hh fiber
    k.flat ∩ (fun z => e (plane z)) ⁻¹' closedBall 0 r =
      (fun z => e (plane z)) ⁻¹' clippedWallContact W.domain g.val p (a • innerSL ℝ u.val) h r := by
  intro e k
  have contact := wallPointKink_contact W g x hx u p ha hh fiber
  change (plane ⁻¹' contactSet _ _ k.mid) ∩ _ = _
  rw [contact]
  ext z
  exact and_comm

end AFEquality.Parabolic
