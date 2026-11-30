/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallLeafFrame
import AFEquality.ParabolicContacts
import AFEquality.MixedHessianFlux

/-! The two kinked flats used in the wall argument are singleton
subgradient cuts. This identification includes their boundary contacts. -/

noncomputable section
namespace AFEquality.Extrusion.WallCut
open Set MeasureTheory Parabolic MixedChartWindow WallLeaf
open scoped RealInnerProductSpace NNReal

/-- The kink segment at a base point in a chart adapted to the plane. -/
structure Kink (W : MixedChartWindow 3) (g : W.Entry) where
  base : Space 2
  q : Space 3
  k : ℝ≥0
  positive : 0 < k
  base_mem : plane base ∈ W.domain
  slopes : {p | innerSL ℝ p ∈ subgradOn W.domain g.val (plane base)} =
    (fun t : ℝ => q + t • normal) '' Icc 0 (k:ℝ)

namespace Kink
variable {W : MixedChartWindow 3} {g : W.Entry} (h : Kink W g)

def mid := innerSL ℝ (h.q+((h.k:ℝ)/2) • normal)

def flat := plane ⁻¹' contactSet W.domain g.val h.mid

theorem at_base {t : ℝ} (ht : t ∈ Icc 0 (h.k:ℝ)) :
    innerSL ℝ (h.q+t • normal) ∈ subgradOn W.domain g.val (plane h.base) := by
  change _ ∈ {p | innerSL ℝ p ∈ subgradOn W.domain g.val (plane h.base)}
  rw [h.slopes]; exact ⟨t,ht,rfl⟩

theorem middle_contact : plane h.base ∈ contactSet W.domain g.val h.mid :=
  ⟨h.base_mem,h.at_base ⟨div_nonneg h.k.coe_nonneg (by norm_num),half_le_self h.k.coe_nonneg⟩⟩

private theorem normal_plane (x : Space 2) : ⟪normal,plane x⟫ = 0 := by
  simp [normal,plane,EuclideanSpace.inner_single_left,insertZero]

private theorem mid_plane (x : Space 2) : h.mid (plane x) = ⟪h.q,plane x⟫ := by
  simp [mid,inner_add_left,real_inner_smul_left,normal_plane]

theorem endpoint_support {z : Space 2} (hz : z ∈ h.flat) :
    innerSL ℝ h.q ∈ subgradOn W.domain g.val (plane z) := by
  have lo : innerSL ℝ h.q ∈ subgradOn W.domain g.val (plane h.base) := by
    simpa using h.at_base (t:=0) ⟨le_rfl,h.k.coe_nonneg⟩
  have eq := contact_intercept (show plane z ∈ contactSet W.domain g.val h.mid from hz) h.middle_contact
  rw [h.mid_plane,h.mid_plane] at eq
  intro y hy
  have b := lo y hy
  change g.val (plane h.base)+⟪h.q,y-plane h.base⟫ ≤ _ at b
  change g.val (plane z)+⟪h.q,y-plane z⟫ ≤ _
  rw [inner_sub_right] at b ⊢
  linarith

theorem image_flat : plane '' h.flat = contactSet W.domain g.val h.mid := by
  apply Subset.antisymm (image_preimage_subset _ _)
  intro z hz
  have eq := contact_intercept hz h.middle_contact
  have lo := h.at_base (t:=0) ⟨le_rfl,h.k.coe_nonneg⟩ z hz.1
  have hi := h.at_base (t:=(h.k:ℝ)) ⟨h.k.coe_nonneg,le_rfl⟩ z hz.1
  simp only [innerSL_apply_apply,zero_smul,add_zero,inner_sub_right,inner_add_left,
    real_inner_smul_left,mid,normal_plane,mul_zero] at lo hi eq
  rw [normal_plane,mul_zero,add_zero] at eq
  have pos : (0:ℝ) < h.k := h.positive
  have orth : ⟪normal,z⟫ = 0 := by
    rcases lt_trichotomy ⟪normal,z⟫ 0 with hn|he|hp
    · nlinarith only [lo,eq,mul_neg_of_pos_of_neg pos hn]
    · exact he
    · nlinarith only [hi,eq,mul_pos pos hp]
  have z0 : z 0 = 0 := by simpa [normal,EuclideanSpace.inner_single_left] using orth
  have lift : plane (projection z) = z := by
    ext j
    refine Fin.cases ?_ (fun a => ?_) j <;> simp [plane,projection,dropCoordinate,insertZero,z0]
  exact ⟨projection z,show plane (projection z) ∈ _ from lift ▸ hz,lift⟩

theorem slope_cut : slopeHit W.domain g.val {h.mid} = plane '' h.flat := by
  rw [h.image_flat]
  ext x
  change (x ∈ W.domain ∧ ∃ p ∈ subgradOn W.domain g.val x, p ∈ ({h.mid} : Set _)) ↔ _
  simp [contactSet]

theorem measurable_flat : MeasurableSet h.flat := by
  let f (x : Space 3) := g.val x-h.mid x
  let b := f (plane h.base)
  have eq : contactSet W.domain g.val h.mid = W.domain ∩ f ⁻¹' {b} := by
    ext x
    refine ⟨fun hx => ⟨hx.1,contact_intercept hx h.middle_contact⟩,fun hx => ⟨hx.1,?_⟩⟩
    intro y hy
    have val : g.val x-h.mid x = g.val (plane h.base)-h.mid (plane h.base) := hx.2
    have l := h.middle_contact.2 y hy
    rw [map_sub] at l ⊢; linarith
  have cf : ContinuousOn f W.domain := (g.property.continuousOn W.isOpen).sub h.mid.continuous.continuousOn
  obtain ⟨K,ck,same⟩ := continuousOn_iff_isClosed.mp cf {b} isClosed_singleton
  unfold flat
  rw [eq,inter_comm,same]
  exact (ck.measurableSet.inter W.isOpen.measurableSet).preimage plane_embedding.continuous.measurable

end Kink
end AFEquality.Extrusion.WallCut
