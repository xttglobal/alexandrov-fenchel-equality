/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.OneSidedNormals
import AFEquality.ErosionAreaTransfer
import AFEquality.SupportSlotTools

/-! The segment comparison at an arbitrary normal with a hyperplane of
symmetric flat directions. -/

noncomputable section
namespace AFEquality
open Set Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace

/-- The open cap where the spike alone maximizes has zero mixed area
for every choice of the other reference bodies. -/
private theorem spike_support_height {m : ℕ} (tip : Space (m+2)) (C : Fin m → Body (m+2)) :
    let H := hullPair (ballBody (m+2)) (pointBody tip)
    ∀ u ∈ (mixedAreaMeasure (Fin.cons H C)).toMeasure.support, ⟪u.val,tip⟫ ≤ 1 := by
  intro H
  let C' : Fin (m+1) → Body (m+2) := Fin.cons H C
  have upper := upper_support_bodies C'
  apply (upper.1.trans upper.2).trans
  have closed : IsClosed {v : Sphere (m+2) | ⟪v.val,tip⟫ ≤ 1} :=
    isClosed_le (continuous_subtype_val.inner continuous_const) continuous_const
  apply closure_minimal _ closed
  intro u ext
  change ⟪u.val,tip⟫ ≤ 1
  by_contra! strict
  have unit := mem_sphere_zero_iff_norm.mp u.property
  let W := {v : Space (m+2) | ‖v‖ < ⟪v,tip⟫}
  have openW : IsOpen W := isOpen_lt continuous_norm (continuous_id.inner continuous_const)
  have inside : u.val ∈ W := by change ‖u.val‖ < _; rwa [unit]
  have eq (v : Space (m+2)) (hv : v ∈ W) : h H v=⟪v,tip⟫ := by
    rw [show H=hullPair (ballBody _) (pointBody tip) from rfl,h_hullPair,h_ball,h_point,max_eq_right hv.le]
  have full : Submodule.span ℝ (touchingCone H u.val) = ⊤ := by
    apply top_unique
    intro d _
    rw [← SetLike.mem_coe,← symmetricFlatDirections_support]
    have plus : Continuous (fun t : ℝ => u.val+t • d) := by fun_prop
    have minus : Continuous (fun t : ℝ => u.val-t • d) := by fun_prop
    have near : W ∈ 𝓝 u.val := openW.mem_nhds inside
    have p : ∀ᶠ t : ℝ in 𝓝 0, u.val+t • d ∈ W :=
      (plus.tendsto 0) (by simpa using near : W ∈ 𝓝 (u.val+(0:ℝ) • d))
    have q : ∀ᶠ t : ℝ in 𝓝 0, u.val-t • d ∈ W :=
      (minus.tendsto 0) (by simpa using near : W ∈ 𝓝 (u.val-(0:ℝ) • d))
    obtain ⟨t,⟨pt,qt⟩,tp⟩ := (((p.and q).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
    exact ⟨t,tp,by rw [eq _ pt,eq _ qt,eq _ inside,inner_add_left,inner_sub_left]; ring⟩
  have rank := ext {0} (Finset.singleton_nonempty 0)
  change ({0} : Finset (Fin (m+1))).card ≤ Module.finrank ℝ
    (Submodule.span ℝ (touchingCone (∑ j ∈ ({0} : Finset (Fin (m+1))), C' j) u.val))ᗮ at rank
  rw [Finset.card_singleton,Finset.sum_singleton] at rank
  change 1 ≤ Module.finrank ℝ (Submodule.span ℝ (touchingCone H u.val))ᗮ at rank
  rw [full,Submodule.top_orthogonal_eq_bot,finrank_bot] at rank
  omega

/-- Every normal in the canonical mixed support with a segment in the
first slot belongs to the mixed support with the original body in that
slot if the segment is orthogonal to the touching hyperplane there. -/
theorem support_at_touching_hyperplane {m : ℕ} (K : Body (m+2)) (C : Fin m → Body (m+2))
    (u w : Sphere (m+2))
    (plane : ∀ v, v ∈ Submodule.span ℝ (touchingCone K u.val) ↔ ⟪v,w.val⟫=0)
    (segment : u ∈ (mixedAreaMeasure (Fin.cons (segmentBody 0 w.val) C)).toMeasure.support) :
    u ∈ (mixedAreaMeasure (Fin.cons K C)).toMeasure.support := by
  by_contra out
  obtain ⟨r,hr,sides⟩ := spike_one_sided K u w plane
  obtain ⟨d,hd,outside⟩ := Metric.isOpen_iff.mp
    (mixedAreaMeasure (Fin.cons K C)).toMeasure.isOpen_compl_support u out
  let δ := min r d
  have pos : 0 < δ := lt_min hr hd
  let s := 1+δ^2/4
  let tip := s • u.val
  let B := ballBody (m+2)
  let H := hullPair B (pointBody tip)
  have unit (v : Sphere (m+2)) := mem_sphere_zero_iff_norm.mp v.property
  have cap (v : Sphere (m+2)) (hv : 1 ≤ ⟪v.val,tip⟫) : ‖v.val-u.val‖ < δ := by
    by_contra! far
    have f := pow_le_pow_left₀ pos.le far 2
    rw [norm_sub_sq_real,unit,unit] at f
    change 1 ≤ ⟪v.val,s • u.val⟫ at hv
    rw [real_inner_smul_right] at hv
    have s0 : 0 ≤ s := by dsimp [s]; positivity
    have mul := mul_le_mul_of_nonneg_left (show ⟪v.val,u.val⟫ ≤ 1-δ^2/2 by linarith) s0
    dsimp only [s] at hv mul
    nlinarith only [hv,mul,sq_pos_of_pos pos,sq_nonneg (δ^2)]
  have val (v : Sphere (m+2)) : sphereSupport H v=max 1 ⟪v.val,tip⟫ := by
    change h (hullPair (ballBody _) _) _=_
    rw [h_hullPair,h_unitBall,h_point]
  have side := sides tip (fun v hv => mem_ball_iff_norm.mpr ((cap v hv).trans_le (min_le_left ..)))
  obtain ⟨k,hk⟩ := K.nonempty
  have inc : (B : Set (Space (m+2))) ⊆ H :=
    subset_union_left.trans ((subset_convexHull ℝ _).trans subset_closure)
  have zero : (0 : Space (m+2)) ∈ interior (B : Set _) :=
    interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self zero_lt_one)
  have full := mem_interior_body_add K H hk (interior_mono inc zero)
  have eq : EqOn (sphereSupport H) (sphereSupport B)
      (mixedAreaMeasure (Fin.cons (K+H) C)).toMeasure.support := by
    rw [area_cons_add,Measure.support_add]
    intro v hv
    rw [val,show sphereSupport B v=1 from h_unitBall v,max_eq_left]
    rcases hv with hv|hv
    · by_contra! high
      exact outside (show v ∈ ball u d from (cap v high.le).trans_le (min_le_right ..)) hv
    · exact spike_support_height tip C v hv
  have agree := area_contact_transfers_to_segment C (K+H) H B full w side
    (fun v => by rw [val,show sphereSupport B v=1 from h_unitBall v]; exact le_max_left ..) eq segment
  rw [val,show sphereSupport B u=1 from h_unitBall u] at agree
  have tipU : ⟪u.val,tip⟫=s := by simp [tip,real_inner_smul_right,real_inner_self_eq_norm_sq,unit]
  rw [tipU] at agree
  have hs : 1 < s := by dsimp [s]; linarith [sq_pos_of_pos pos]
  exact hs.not_ge ((le_max_right 1 s).trans_eq agree)

end AFEquality
