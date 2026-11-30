/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NormalPlanePatch
import AFEquality.SegmentErosion

/-! A ball with a single radial spike localizes the nonsmooth normal cones.
If the touching span of the original body is a hyperplane, each resulting
normal cone stays on one side of that hyperplane. -/

noncomputable section
namespace AFEquality
open Set Metric
open scoped RealInnerProductSpace

private theorem spike_shared_normals {n : ℕ} (tip : Space n) {y z : Sphere n} (ne : y ≠ z)
    {b : Space n} (hy : b ∈ exposedFace (hullPair (ballBody n) (pointBody tip)) y.val)
    (hz : b ∈ exposedFace (hullPair (ballBody n) (pointBody tip)) z.val) :
    1 ≤ ⟪y.val,tip⟫ ∧ 1 ≤ ⟪z.val,tip⟫ := by
  let H := hullPair (ballBody n) (pointBody tip)
  have unit (v : Sphere n) := mem_sphere_zero_iff_norm.mp v.property
  have delta : 0 < ‖y.val-z.val‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => ne (Subtype.ext e)))
  have ns := norm_sub_sq_real y.val z.val
  have na := norm_add_sq_real y.val z.val
  rw [unit,unit] at ns na
  have small : ‖y.val+z.val‖ < 2 := by nlinarith only [ns,na,sq_pos_of_pos delta,norm_nonneg (y.val+z.val)]
  have l := hy.2
  have r := hz.2
  rw [h_hullPair,h_unitBall,h_point] at l r
  have bound : ⟪y.val+z.val,b⟫ ≤ h H (y.val+z.val) := le_support H (innerSL ℝ _) hy.1
  change ⟪y.val+z.val,b⟫ ≤ h (hullPair (ballBody n) (pointBody tip)) (y.val+z.val) at bound
  rw [inner_add_left,h_hullPair,h_ball,h_point,inner_add_left,l,r] at bound
  rcases le_max_iff.mp bound with impossible | h
  · linarith only [impossible,small,le_max_left 1 ⟪y.val,tip⟫,le_max_left 1 ⟪z.val,tip⟫]
  · constructor <;> linarith only [h,le_max_left 1 ⟪y.val,tip⟫,le_max_left 1 ⟪z.val,tip⟫,
      le_max_right 1 ⟪y.val,tip⟫,le_max_right 1 ⟪z.val,tip⟫]

private theorem split_active_sum {n : ℕ} {K H : Body n} {k b v : Space n}
    (hk : k ∈ K) (hb : b ∈ H) (active : ⟪v,k+b⟫ = h (K+H) v) :
    k ∈ exposedFace K v ∧ b ∈ exposedFace H v := by
  have l : ⟪v,k⟫ ≤ h K v := le_support K (innerSL ℝ _) hk
  have r : ⟪v,b⟫ ≤ h H v := le_support H (innerSL ℝ _) hb
  rw [h_add,inner_add_right] at active
  exact ⟨⟨hk,by linarith⟩,⟨hb,by linarith⟩⟩

/-- The radius controls how tightly the spike's closed cap must be contained
in the given flat patch. -/
theorem spike_one_sided {n : ℕ} (K : Body n) (u w : Sphere n)
    (plane : ∀ v, v ∈ Submodule.span ℝ (touchingCone K u.val) ↔ ⟪v,w.val⟫=0) :
    ∃ r : ℝ, 0 < r ∧ ∀ tip : Space n, (∀ y : Sphere n, 1 ≤ ⟪y.val,tip⟫ → y.val ∈ ball u.val r) →
      let A := K+hullPair (ballBody n) (pointBody tip)
      ∀ v : Sphere n, ∃ x ∈ exposedFace A v.val,
        (∀ y : Sphere n, ⟪y.val,x⟫ = sphereSupport A y → 0 ≤ ⟪y.val,w.val⟫) ∨
        (∀ y : Sphere n, ⟪y.val,x⟫ = sphereSupport A y → ⟪y.val,w.val⟫ ≤ 0) := by
  obtain ⟨r,hr,patch⟩ := touchingSpan_relative_patch K u.val
  refine ⟨r,hr,?_⟩
  intro tip cap A v
  obtain ⟨x,hx⟩ := exposedFace_nonempty A v.val
  refine ⟨x,hx,?_⟩
  obtain ⟨k,hk,b,hb,eq⟩ := hx.1
  subst x
  by_contra! crossed
  obtain ⟨⟨y,hy,lo⟩,⟨z,hz,hi⟩⟩ := crossed
  have ne : y ≠ z := by intro eq; subst z; linarith
  obtain ⟨ky,by'⟩ := split_active_sum hk hb hy
  obtain ⟨kz,bz⟩ := split_active_sum hk hb hz
  obtain ⟨ly,lz⟩ := spike_shared_normals tip ne by' bz
  let Y := ⟪y.val,w.val⟫
  let Z := ⟪z.val,w.val⟫
  have den : 0 < Z-Y := sub_pos.mpr (lo.trans hi)
  let a := Z/(Z-Y)
  let d := -Y/(Z-Y)
  have ap : 0 < a := div_pos hi den
  have dp : 0 < d := div_pos (neg_pos.mpr lo) den
  have sum : a+d=1 := by dsimp [a,d]; field_simp; ring
  let c := a • y.val + d • z.val
  have zero : ⟪c,w.val⟫=0 := by
    rw [show c=a • y.val+d • z.val from rfl,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    change a*Y+d*Z=0
    dsimp only [a,d]
    ring
  have uz := (plane u.val).mp (Submodule.subset_span (mem_touchingCone K u.val))
  have cu := (plane (c-u.val)).mpr (by rw [inner_sub_left,zero,uz,sub_self])
  have near : c ∈ ball u.val r := (convex_ball _ _) (cap y ly) (cap z lz) ap.le dp.le sum
  have bad := (plane _).mp (patch c near cu (normal_chord_flat K ky kz ap dp sum))
  rw [inner_sub_left] at bad
  linarith

end AFEquality
