/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapExclusion

/-! The short-ray and gap-end consequences of the segment exclusion and
the two-scale argument. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter
open scoped Topology

/-- The short-return property, for each orientation of a flat line.
If a short ray contained only non-extreme points, translating its anchor
slightly inside it would produce the forbidden closed test segment. -/
theorem short_rays_meet_extreme {C N K E : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ}
    (hc : IsClosed C) (inc : N ⊆ C) (op : IsOpen N) (cont : ∀ i, ContinuousOn (F i) C)
    (compact : IsCompact K) (piece : ∀ x ∈ K, x ∈ N ∧ height x = 0)
    (rule : ∀ i z, z ∈ N → height z = 0 → ∀ v ∈ flatDirectionsOn C (F i) z, graphRulingDirection i z v)
    (ℓ : ℝ) (pos : 0 < ℓ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ thickening ρ K, ∀ (v : Sphere 3) (i : Fin 3),
      (∃ a b : ℝ, ∀ t, x+t • v.val ∈ N → F i (x+t • v.val) = a*t+b) →
      (∀ j t, t ∈ Ioo 0 ℓ → x+t • v.val ∉ E →
        ∃ a b : ℝ, (fun z : ℝ => F j (x+z • v.val)) =ᶠ[𝓝 t] (fun z => a*z+b)) →
      ∃ t ∈ Ioo 0 ℓ, x+t • v.val ∈ E := by
  obtain ⟨ρ,positive,avoid⟩ := long_nonextreme_segments_away hc inc op cont compact piece rule (ℓ/2) (half_pos pos)
  refine ⟨ρ,positive,?_⟩
  intro x near v i support localGerms
  by_contra! missing
  obtain ⟨k,kin,close⟩ := mem_thickening_iff.mp near
  obtain ⟨τ,τ₀,τ₁⟩ := exists_between (lt_min (half_pos pos) (sub_pos.mpr close))
  let y := x+τ • v.val
  have shift (z : ℝ) : y+z • v.val = x+(τ+z) • v.val := by dsimp [y]; module
  have near' : y ∈ thickening ρ K := by
    apply mem_thickening_iff.mpr
    refine ⟨k,kin,(dist_triangle _ x k).trans_lt ?_⟩
    dsimp [y]
    rw [dist_eq_norm (x+τ • v.val) x,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos τ₀,
      mem_sphere_zero_iff_norm.mp v.property,mul_one] <;> linarith [τ₁.trans_le (min_le_right _ _)]
  apply avoid y near' v i 0 (ℓ/2) le_rfl (half_pos pos).le (by linarith)
  · obtain ⟨a,b,line⟩ := support
    refine ⟨a,a*τ+b,fun t inside => ?_⟩
    rw [shift] at inside ⊢
    rw [line _ inside]
    ring
  · intro j t ht
    have good : τ+t ∈ Ioo 0 ℓ := ⟨by linarith [ht.1],by linarith [ht.2,τ₁.trans_le (min_le_left _ _)]⟩
    obtain ⟨a,b,aff⟩ := localGerms j _ good (missing _ good)
    have cv : Tendsto (fun z : ℝ => τ+z) (𝓝 t) (𝓝 (τ+t)) := continuous_const.continuousAt.add continuousAt_id
    refine ⟨a,a*τ+b,?_⟩
    filter_upwards [cv aff] with z hz
    rw [shift,hz]
    ring

/-- The first returning extreme point exists, occurs within
the prescribed ray, and bounds a gap with no intervening extreme point. -/
theorem first_extreme_after_initial_gap {T : Set ℝ} {ℓ τ : ℝ} (τpos : 0 < τ)
    (gap : Disjoint (Ioo 0 τ) T) (closed : IsClosed (Icc 0 ℓ ∩ T))
    (returns : (Ioo 0 ℓ ∩ T).Nonempty) :
    ∃ q ∈ T, q ∈ Ioo 0 ℓ ∧ τ ≤ q ∧ Disjoint (Ioo 0 q) T := by
  obtain ⟨w,⟨w₀,w₁⟩,wt⟩ := returns
  have before : τ ≤ w := le_of_not_gt (fun h => disjoint_left.mp gap ⟨w₀,h⟩ wt)
  let A := Icc τ w ∩ (Icc 0 ℓ ∩ T)
  have ca : IsCompact A := isCompact_Icc.inter_right closed
  have wn : w ∈ A := ⟨⟨before,le_rfl⟩,⟨w₀.le,w₁.le⟩,wt⟩
  obtain ⟨q,hq,least⟩ := ca.exists_isMinOn ⟨w,wn⟩ continuous_id.continuousOn
  refine ⟨q,hq.2.2,⟨τpos.trans_le hq.1.1,hq.1.2.trans_lt w₁⟩,hq.1.1,disjoint_left.mpr ?_⟩
  intro z hz zt
  have zτ : τ ≤ z := le_of_not_gt (fun h => disjoint_left.mp gap ⟨hz.1,h⟩ zt)
  have zn : z ∈ A := ⟨⟨zτ,hz.2.le.trans hq.1.2⟩,⟨hz.1.le,hz.2.le.trans hq.2.1.2⟩,zt⟩
  exact (not_lt_of_ge (least zn)) hz.2

/-- The two-scale step. Relative closedness supplies the last extreme
point before a candidate missing point. The lower bound on gap length
from the gap-length bound then contradicts a return at the smaller scale
from the compact separation of non-extreme segments. All parameters
refer to one oriented line. -/
theorem line_no_gap_of_two_scales {T : Set ℝ} {q h : ℝ} (qpos : 0 ≤ q) (atZero : 0 ∈ T)
    (closed : IsClosed (Icc 0 q ∩ T))
    (shortReturn : ∀ t ∈ Ico 0 q, t ∈ T → ∃ s ∈ Ioo 0 h, t+s ∈ T)
    (longGap : ∀ t ∈ Ico 0 q, t ∈ T → (∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo 0 ε, t+s ∉ T) →
      ∀ s ∈ Ioo 0 h, t+s ∉ T) : q ∈ T := by
  by_contra missing
  let A := Icc 0 q ∩ T
  have compact : IsCompact A := isCompact_Icc.of_isClosed_subset closed inter_subset_left
  obtain ⟨t,ht,greatest⟩ := compact.exists_isMaxOn ⟨0,⟨⟨le_rfl,qpos⟩,atZero⟩⟩ continuous_id.continuousOn
  have tq : t < q := lt_of_le_of_ne ht.1.2 (fun e => missing (e ▸ ht.2))
  have index : t ∈ Ico 0 q := ⟨ht.1.1,tq⟩
  obtain ⟨s,short,back⟩ := shortReturn t index ht.2
  apply longGap t index ht.2 _ s short back
  refine ⟨q-t,sub_pos.mpr tq,?_⟩
  intro u hu ut
  have member : t+u ∈ A := ⟨⟨by linarith [ht.1.1,hu.1],by linarith [hu.2]⟩,ut⟩
  exact (not_lt_of_ge (greatest member)) (by change t < t+u; linarith [hu.1])

end AFEquality.Parabolic
