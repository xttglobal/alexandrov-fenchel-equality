/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BoundaryEnvelope
import AFEquality.Subgradients
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.IntermediateValue

/-! Convexity after replacing a function on a ball by its boundary envelope. -/

noncomputable section
namespace AFEquality
open Set Metric
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a finite convex function, an interior subgradient supports the function even
at boundary points where continuity has not been assumed. -/
theorem subgradOn_interior_eq {D : Set E} {F : E → ℝ} (hc : ConvexOn ℝ D F)
    {x : E} (hx : x ∈ interior D) : subgradOn (interior D) F x = subgradOn D F x := by
  ext p
  refine ⟨?_,fun h y hy => h y (interior_subset hy)⟩
  intro h y hy
  let z := (1/2 : ℝ) • x + (1/2 : ℝ) • y
  have hz : z ∈ interior D := hc.1.openSegment_interior_self_subset_interior hx hy
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  have lower := h z hz
  have upper : F z ≤ 1/2 * F x + 1/2 * F y := hc.2 (interior_subset hx) hy
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [map_sub,z,map_add,map_smul,smul_eq_mul] at lower ⊢
  dsimp [z] at upper
  linarith

private theorem convexOn_of_subgradOn {Ω : Set E} (hΩ : Convex ℝ Ω) {F : E → ℝ}
    (sub : ∀ x ∈ Ω, (subgradOn Ω F x).Nonempty) : ConvexOn ℝ Ω F := by
  refine ⟨hΩ,?_⟩
  intro x hx y hy a b ha hb he
  let z := a • x + b • y
  obtain ⟨p,hp⟩ := sub z (hΩ hx hy ha hb he)
  have l := mul_le_mul_of_nonneg_left (hp x hx) ha
  have r := mul_le_mul_of_nonneg_left (hp y hy) hb
  have eq : p z = a * p x + b * p y := by simp [z]
  simp only [map_sub] at l r
  change F z ≤ a*F x+b*F y
  nlinarith only [l,r,eq,congrArg (fun t : ℝ => t * F z) he,congrArg (fun t : ℝ => t * p z) he]

/-- A convex majorant on a closed ball may replace a convex function there when
they agree on the sphere. For each interior supporting plane, its inequality at a
sphere crossing and convexity of the old function extend the plane beyond the ball. -/
theorem convexOn_patch_closedBall [Nontrivial E] {Ω : Set E} (ho : IsOpen Ω)
    {φ F : E → ℝ} (hf : ConvexOn ℝ Ω φ) (c : E) {r : ℝ} (hr : 0 < r)
    (hin : closedBall c r ⊆ Ω) (hF : ConvexOn ℝ (closedBall c r) F)
    (major : ∀ x ∈ closedBall c r, φ x ≤ F x) (agree : EqOn F φ (sphere c r)) :
    ConvexOn ℝ Ω ((closedBall c r).piecewise F φ) := by
  classical
  let G := (closedBall c r).piecewise F φ
  have old (y : E) : φ y ≤ G y := by
    by_cases hy : y ∈ closedBall c r
    · simpa only [G,piecewise_eq_of_mem _ _ _ hy] using major y hy
    · simp only [G,piecewise_eq_of_notMem _ _ _ hy,le_refl]
  apply convexOn_of_subgradOn hf.1
  intro x hx
  by_cases hxi : x ∈ ball c r
  · have hxD := ball_subset_closedBall hxi
    have hxi' : x ∈ interior (closedBall c r) := by
      rwa [interior_closedBall c hr.ne']
    obtain ⟨p,hp⟩ := subgradOn_nonempty isOpen_interior
      (hF.subset interior_subset hF.1.interior) hxi'
    rw [subgradOn_interior_eq hF hxi'] at hp
    refine ⟨p,?_⟩
    intro y hy
    change G x + p (y-x) ≤ G y
    rw [show G x = F x from piecewise_eq_of_mem _ _ _ hxD]
    by_cases hyD : y ∈ closedBall c r
    · simpa only [G,piecewise_eq_of_mem _ _ _ hyD] using hp y hyD
    rw [show G y = φ y from piecewise_eq_of_notMem _ _ _ hyD]
    let z (s : ℝ) := (1-s) • x + s • y
    have hdist : Continuous (fun s => dist (z s) c) := by unfold z; fun_prop
    have hlo : dist (z 0) c < r := by simpa [z] using hxi
    have hhi : r < dist (z 1) c := by simpa [z,mem_closedBall] using lt_of_not_ge hyD
    obtain ⟨s,hs,hz⟩ := intermediate_value_Ioo (a := (0:ℝ)) (b := 1) zero_le_one
      hdist.continuousOn (show r ∈ Ioo (dist (z 0) c) (dist (z 1) c) from ⟨hlo,hhi⟩)
    have bound := hp (z s) (sphere_subset_closedBall (show z s ∈ sphere c r from hz))
    rw [agree hz] at bound
    have upper : φ (z s) ≤ (1-s)*φ x+s*φ y :=
      hf.2 hx hy (sub_nonneg.mpr hs.2.le) hs.1.le (by ring)
    have upper' := mul_le_mul_of_nonneg_left (major x hxD) (sub_nonneg.mpr hs.2.le)
    have eval : p (z s-x) = s*p (y-x) := by simp [z,map_sub]; ring
    rw [eval] at bound
    apply (mul_le_mul_iff_of_pos_left hs.1).mp
    linarith only [bound,upper,upper',show s*(F x+p (y-x)) = s*F x+s*p (y-x) by ring]
  · obtain ⟨p,hp⟩ := subgradOn_nonempty ho hf hx
    have atx : G x = φ x := by
      by_cases hxD : x ∈ closedBall c r
      · have hbd : x ∈ sphere c r := (le_antisymm hxD (le_of_not_gt hxi))
        exact (piecewise_eq_of_mem _ _ _ hxD).trans (agree hbd)
      · exact piecewise_eq_of_notMem _ _ _ hxD
    exact ⟨p,fun y hy => by change G x+p (y-x) ≤ G y; rw [atx]; exact (hp y hy).trans (old y)⟩

/-- The patched envelope is convex, including at the junction with the sphere. -/
theorem convexOn_patched_boundaryEnvelope [Nontrivial E] {Ω : Set E} (ho : IsOpen Ω)
    {φ : E → ℝ} (hf : ConvexOn ℝ Ω φ) (c : E) {r : ℝ} (hr : 0 < r)
    (hin : closedBall c r ⊆ Ω) :
    ConvexOn ℝ Ω ((closedBall c r).piecewise (boundaryEnvelope (sphere c r) φ) φ) := by
  have eh := convexHull_sphere_eq_closedBall c hr.le
  have hf' : ConvexOn ℝ (convexHull ℝ (sphere c r)) φ := by
    rw [eh]
    exact hf.subset hin (convex_closedBall c r)
  have hcont := (hf.continuousOn ho).mono (sphere_subset_closedBall.trans hin)
  have hc := isCompact_sphere c r
  apply convexOn_patch_closedBall ho hf c hr hin
  · rw [← eh]
    exact convex_boundaryEnvelope hc hcont
  · intro x hx
    exact le_boundaryEnvelope hc hcont hf' (fun _ _ => le_rfl) (eh.symm ▸ hx)
  · exact boundaryEnvelope_eq_on_boundary hc hcont hf'

end AFEquality
