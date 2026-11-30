/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallPointFrame
import AFEquality.WallCutContact

/-! The slope intervals in a box witness are the two
coordinate kinks used by the planar cut divergence theorem. -/

noncomputable section
namespace AFEquality.Parabolic

open Set Extrusion Extrusion.WallLeaf Extrusion.MixedChartWindow
open scoped NNReal RealInnerProductSpace

def framedSlope (e : Space 3 ≃ᵃⁱ[ℝ] Space 3) (p : Space 3 →L[ℝ] ℝ) : Space 3 :=
  e.linearIsometryEquiv.symm ((InnerProductSpace.toDual ℝ (Space 3)).symm p)

theorem physical_framedSlope (e : Space 3 ≃ᵃⁱ[ℝ] Space 3) (p : Space 3 →L[ℝ] ℝ) :
    innerSL ℝ (e.linearIsometryEquiv (framedSlope e p)) = p := by
  rw [framedSlope,LinearIsometryEquiv.apply_symm_apply]
  exact (InnerProductSpace.toDual ℝ (Space 3)).apply_symm_apply _

theorem wallSlope_transport (W : MixedChartWindow 3) (e : Space 3 ≃ᵃⁱ[ℝ] Space 3)
    (g : W.Entry) (v y : Space 3) (hy : e y ∈ W.domain) :
    innerSL ℝ (e.linearIsometryEquiv v) ∈ subgradOn W.domain g.val (e y) ↔
    innerSL ℝ v ∈ subgradOn (frameWindow W e).domain (frameEntry W e g).val y := by
  change innerSL ℝ (e.linearIsometryEquiv v) ∈ subgradOn W.domain g.val (e y) ↔
    innerSL ℝ v ∈ subgradOn (e ⁻¹' W.domain) (g.val ∘ e) y
  have h := slope_frame e (Ω:=W.domain) (f:=g.val) (g:=g.val ∘ e)
    (l:=0) (c:=0) (fun z _ => by simp) hy v
  rw [add_zero] at h
  exact h

theorem framedSlope_along_normal (x : Space 3) (u : Sphere 3) (p : Space 3 →L[ℝ] ℝ)
    (a t : ℝ) :
    let e := wallPointFrame x u
    innerSL ℝ (e.linearIsometryEquiv (framedSlope e p + (t*a) • normal)) =
      p+t • (a • innerSL ℝ u.val) := by
  intro e
  have eq := physical_framedSlope e p
  ext y
  have h := congrArg (fun c : Space 3 →L[ℝ] ℝ => c y) eq
  change ⟪e.linearIsometryEquiv (framedSlope e p),y⟫ = p y at h
  rw [map_add,map_smul]
  change ⟪e.linearIsometryEquiv (framedSlope e p)+(t*a) • e.linearIsometryEquiv normal,y⟫ =
    p y+t*(a*⟪u.val,y⟫)
  rw [inner_add_left,real_inner_smul_left,h,show e.linearIsometryEquiv normal = u.val from wallPointFrame_normal x u]
  ring

def wallPointKink (W : MixedChartWindow 3) (g : W.Entry) (x : Space 3)
    (hx : x ∈ W.domain) (u : Sphere 3) (p : Space 3 →L[ℝ] ℝ) {a h : ℝ}
    (ha : 0<a) (hh : 0<h) (fiber : subgradOn W.domain g.val x =
      (fun t : ℝ => p+t • (a • innerSL ℝ u.val)) '' Icc 0 h) :
    WallCut.Kink (frameWindow W (wallPointFrame x u)) (frameEntry W (wallPointFrame x u) g) := by
  let e := wallPointFrame x u
  have at0 : e (plane 0) = x := by simp [e]
  have loc (v : Space 3) := wallSlope_transport W e g v (plane 0) (at0.symm ▸ hx)
  have inj : Function.Injective (fun v : Space 3 => innerSL ℝ (e.linearIsometryEquiv v)) :=
    (InnerProductSpace.toDual ℝ (Space 3)).injective.comp e.linearIsometryEquiv.injective
  have base_mem : plane (0 : Space 2) ∈ (frameWindow W e).domain := by
    change e (plane 0) ∈ W.domain
    rwa [at0]
  refine ⟨0,framedSlope e p,⟨h*a,(mul_pos hh ha).le⟩,mul_pos hh ha,base_mem,?_⟩
  ext v
  change innerSL ℝ v ∈ subgradOn (frameWindow W e).domain (frameEntry W e g).val (plane 0) ↔ _
  rw [← loc v,at0,fiber]
  constructor
  · rintro ⟨t,ht,eq⟩
    exact ⟨t*a,⟨mul_nonneg ht.1 ha.le,mul_le_mul_of_nonneg_right ht.2 ha.le⟩,
      inj ((framedSlope_along_normal x u p a t).trans eq)⟩
  · rintro ⟨s,hs,rfl⟩
    have bd : s≤h*a := hs.2
    refine ⟨s/a,⟨div_nonneg hs.1 ha.le,(div_le_iff₀ ha).mpr bd⟩,?_⟩
    simpa only [div_mul_cancel₀ s ha.ne'] using (framedSlope_along_normal x u p a (s/a)).symm

end AFEquality.Parabolic
