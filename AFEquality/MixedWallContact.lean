/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MinimalContactFace
import AFEquality.MixedHessianFlux
import AFEquality.WallSlopes

/-! Identifying the contact cut at an interior slope of a kink.
The two-sided flat directions are taken in the original domain. -/

noncomputable section
namespace AFEquality.Parabolic
open Set
open Extrusion.MixedChartWindow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem kink_contact_kernel {Ω : Set E} {f : E → ℝ} {p l : E →L[ℝ] ℝ}
    {x y : E} (xc : x ∈ contactSet Ω f p) (yc : y ∈ contactSet Ω f p)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (neg : p-s • l ∈ subgradOn Ω f x)
    (pos : p+t • l ∈ subgradOn Ω f x) : l (y-x) = 0 := by
  have eq := contact_intercept yc xc
  have lower := neg y yc.1
  have upper := pos y yc.1
  change f x + (p-s • l) (y-x) ≤ f y at lower
  change f x + (p+t • l) (y-x) ≤ f y at upper
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,map_sub p] at lower upper
  rcases lt_trichotomy (l (y-x)) 0 with a | a | a
  · linarith only [mul_neg_of_pos_of_neg hs a,lower,eq]
  · exact a
  · linarith only [mul_pos ht a,upper,eq]

/-- The minimal face of a middle-slope contact is the whole contact on a
kinked hyperplane flat. All slopes at the base point persist to the face
boundary. -/
theorem kink_contact_face {Ω : Set E} {f : E → ℝ} (cf : ConvexOn ℝ Ω f)
    {p l : E →L[ℝ] ℝ} {x : E} (xc : x ∈ contactSet Ω f p)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (neg : p-s • l ∈ subgradOn Ω f x)
    (pos : p+t • l ∈ subgradOn Ω f x)
    (tangent : ∀ d, l d=0 → d ∈ flatDirectionsOn Ω f x) :
    let C := contactSet Ω f p
    flatFace C (convex_contactSet cf p) x xc = C ∧
      ∀ y ∈ C, subgradOn Ω f x ⊆ subgradOn Ω f y := by
  intro C
  have germ {y : E} (yc : y ∈ C) : y-x ∈ flatDirectionsOn Ω f x :=
    tangent _ (kink_contact_kernel xc yc hs ht neg pos)
  refine ⟨Subset.antisymm (fun _ hy => hy.1) (fun y hy => ⟨hy,?_⟩),?_⟩
  · have hd := germ hy
    rw [flatDirectionsOn_eq_lineGerms cf xc.1 xc.2] at hd
    exact hd
  intro y yc q hq z hz
  have same := Separator.subgradients_agree_on_flat (germ yc) xc.2 hq
  have eq := contact_intercept yc xc
  have low := hq z hz
  rw [map_sub,map_sub] at same
  rw [map_sub] at low ⊢
  linarith

/-- A singleton slope hit selects exactly its supporting contact. -/
theorem singleton_slope_cut {n : ℕ} (Ω : Set (Space n)) (f : Space n → ℝ)
    (p : Space n →L[ℝ] ℝ) : slopeHit Ω f {p} = contactSet Ω f p := by
  ext x
  change (x ∈ Ω ∧ ∃ q ∈ subgradOn Ω f x, q ∈ ({p} : Set _)) ↔ _
  simp [contactSet]

end AFEquality.Parabolic
