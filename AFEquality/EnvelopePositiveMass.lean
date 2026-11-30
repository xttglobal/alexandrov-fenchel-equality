/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChartMassLimits
import AFEquality.EnvelopeGluing
import AFEquality.EnvelopeContacts

/-! A gap below the boundary envelope forces an open set of interior
subgradients. In particular zero diagonal Monge–Ampère mass forces equality
with the boundary envelope. -/

noncomputable section
namespace AFEquality
open Set Metric MeasureTheory Filter
open scoped Topology RealInnerProductSpace

theorem positive_slope_volume_of_envelope_gap {n : ℕ} [NeZero n] {φ : Space n → ℝ}
    (hf : ConvexOn ℝ univ φ) {c x : Space n} {r : ℝ} (hr : 0 < r) (hx : x ∈ ball c r)
    (gap : φ x < boundaryEnvelope (Metric.sphere c r) φ x) :
    0 < volume (euclideanSlopes φ (ball c r)) := by
  let S := Metric.sphere c r
  let K := closedBall c r
  let g := boundaryEnvelope S φ
  have sphere : convexHull ℝ S = K := convexHull_sphere_eq_closedBall c hr.le
  have hk : IsCompact K := isCompact_closedBall c r
  have hs : IsCompact S := isCompact_sphere c r
  have cφ : Continuous φ := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have hc : ConvexOn ℝ K g := sphere ▸ convex_boundaryEnvelope hs cφ.continuousOn
  have interiorK : interior K = ball c r := interior_closedBall c hr.ne'
  have xi : x ∈ interior K := interiorK ▸ hx
  obtain ⟨p,hp⟩ := subgradOn_nonempty isOpen_interior (hc.subset interior_subset hc.1.interior) xi
  rw [subgradOn_interior_eq hc xi] at hp
  let L := InnerProductSpace.toDual ℝ (Space n)
  let q := L.symm p
  have qp : innerSL ℝ q = p := ContinuousLinearMap.ext fun y => InnerProductSpace.toDual_symm_apply (x := y) (y := p)
  let f (v z : Space n) := φ z - innerSL ℝ v z
  have cf : Continuous (Function.uncurry f) := by
    change Continuous (fun w : Space n × Space n => φ w.2 - ⟪w.1,w.2⟫)
    exact (cφ.comp continuous_snd).sub (continuous_fst.inner continuous_snd)
  let U := {v : Space n | ∃ y ∈ S, IsMinOn (f v) K y}ᶜ
  have ho : IsOpen U := (closed_parameters_of_minimizer f cf hs K).isOpen_compl
  have mem : q ∈ U := by
    rintro ⟨y,hy,hmin⟩
    have low := hp y (sphere_subset_closedBall hy)
    have eq := boundaryEnvelope_eq_on_boundary hs cφ.continuousOn
      (hf.subset (subset_univ _) (convex_convexHull ℝ S)) hy
    change g x + p (y-x) ≤ g y at low
    change g y = φ y at eq
    rw [map_sub,eq] at low
    have h := hmin (ball_subset_closedBall hx)
    change φ y - innerSL ℝ q y ≤ φ x - innerSL ℝ q x at h
    rw [qp] at h
    change φ x < g x at gap
    linarith
  apply (ho.measure_pos volume ⟨q,mem⟩).trans_le
  apply measure_mono
  intro v hv
  have hcv : Continuous (f v) := cf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨z,hz,min⟩ := hk.exists_isMinOn ⟨x,ball_subset_closedBall hx⟩ hcv.continuousOn
  have zi : z ∈ ball c r := lt_of_le_of_ne hz (fun e => hv ⟨z,e,min⟩)
  refine ⟨z,zi,(subgradOn_iff_min ..).mpr ?_⟩
  have convex : ConvexOn ℝ univ (f v) := hf.sub ((innerSL ℝ v).toLinearMap.concaveOn convex_univ)
  have localmin := min.isLocalMin (mem_of_superset (isOpen_ball.mem_nhds zi) ball_subset_closedBall)
  exact IsMinOn.of_isLocalMinOn_of_convexOn (mem_univ z)
    (localmin.on univ) convex

theorem eq_boundaryEnvelope_of_zero_slopes {n : ℕ} [NeZero n] {φ : Space n → ℝ}
    (hf : ConvexOn ℝ univ φ) {c : Space n} {r : ℝ} (hr : 0 < r)
    (zero : volume (euclideanSlopes φ (ball c r)) = 0) :
    EqOn φ (boundaryEnvelope (Metric.sphere c r) φ) (closedBall c r) := by
  have cont : Continuous φ := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have hc := hf.subset (subset_univ _) (convex_convexHull ℝ (Metric.sphere c r))
  have hs := isCompact_sphere c r
  intro x hx
  rcases lt_or_eq_of_le (show dist x c ≤ r from hx) with hi | he
  · have hcv : x ∈ convexHull ℝ (Metric.sphere c r) := (convexHull_sphere_eq_closedBall c hr.le).symm ▸ hx
    exact (le_boundaryEnvelope hs cont.continuousOn hc (fun _ _ => le_rfl) hcv).antisymm
      (le_of_not_gt fun gap => (positive_slope_volume_of_envelope_gap hf hr hi gap).ne' zero)
  · exact (boundaryEnvelope_eq_on_boundary hs cont.continuousOn hc he).symm

/-- Any zero-mass ball has a nonzero symmetric affine direction at every
interior point, for an arbitrary finite convex function on Euclidean space. -/
theorem exists_flat_direction_of_zero_slopes {n : ℕ} [NeZero n] {φ : Space n → ℝ}
    (hf : ConvexOn ℝ univ φ) {c x : Space n} {r : ℝ} (hr : 0 < r) (hx : x ∈ ball c r)
    (hz : volume (euclideanSlopes φ (ball c r)) = 0) :
    ∃ d ∈ symmetricFlatDirections φ x, d ≠ 0 := by
  have eh := convexHull_sphere_eq_closedBall c hr.le
  have env := eq_boundaryEnvelope_of_zero_slopes hf hr hz
  rw [← eh] at env
  obtain ⟨p,hp⟩ := subgradOn_nonempty isOpen_univ hf (mem_univ x)
  have xm : x ∈ convexHull ℝ (Metric.sphere c r) := eh.symm ▸ ball_subset_closedBall hx
  obtain ⟨k,_,v,w,hv,_,hw,h₁,bary⟩ := Parabolic.envelope_contact_simplex (isCompact_sphere c r)
    (subset_univ _) ((hf.continuousOn isOpen_univ).mono (subset_univ _)) env
    (show x ∈ _ ∩ Parabolic.contactSet univ φ p from ⟨xm,mem_univ x,hp⟩)
  cases k with
  | zero => simp at h₁
  | succ k =>
    let j : Fin (k+1) := 0
    refine ⟨v j-x,Parabolic.positive_contact_vertex_flat hf v (fun i => (hv i).2) w
      (fun i => (hw i).le) h₁ bary (hw j),?_⟩
    intro h
    exact (show dist x c < r from hx).ne ((sub_eq_zero.mp h) ▸ (show dist (v j) c = r from (hv j).1))

end AFEquality
