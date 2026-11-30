/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.TouchingProjection
import AFEquality.PolytopeFormula

/-! Finite intersections of the spans of the touching cones of Minkowski summands. -/

noncomputable section
namespace AFEquality
open Set
open scoped RealInnerProductSpace

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

private def tangentSubspace (D : PointedCone ℝ E) (u : E) : Submodule ℝ E where
  carrier := {w | ∃ t : ℝ, 0 ≤ t ∧ t • u+w ∈ D ∧ t • u-w ∈ D}
  zero_mem' := ⟨0,le_rfl,by simp,by simp⟩
  add_mem' := by
    rintro w z ⟨t,ht,htp,htm⟩ ⟨s,hs,hsp,hsm⟩
    refine ⟨t+s,add_nonneg ht hs,?_,?_⟩
    · convert D.add_mem htp hsp using 1
      module
    · convert D.add_mem htm hsm using 1
      module
  smul_mem' := by
    rintro r w ⟨t,ht,hp,hm⟩
    by_cases hr : 0 ≤ r
    · refine ⟨r*t,mul_nonneg hr ht,?_,?_⟩
      · simpa [smul_add,smul_smul] using D.smul_mem hr hp
      · simpa [smul_sub,smul_smul] using D.smul_mem hr hm
    · have hnr : 0 ≤ -r := by linarith
      refine ⟨(-r)*t,mul_nonneg hnr ht,?_,?_⟩
      · convert D.smul_mem hnr hm using 1
        module
      · convert D.smul_mem hnr hp using 1
        module

private theorem raise_bound {D : PointedCone ℝ E} {u x : E} (hu : u ∈ D)
    {t s : ℝ} (hs : t ≤ s) (hx : t • u + x ∈ D) : s • u + x ∈ D := by
  convert D.add_mem (D.smul_mem (sub_nonneg.mpr hs) hu) hx using 1
  module

/-- The span of the touching cone consists of the directions along which a sufficiently
large multiple of the exposing vector can be perturbed on both sides in the normal cone. -/
theorem mem_span_touchingCone_iff (K : Body n) (u w : Space n) :
    w ∈ Submodule.span ℝ (touchingCone K u) ↔ ∃ t : ℝ, 0 ≤ t ∧
      t • u+w ∈ faceNormalCone K u ∧ t • u-w ∈ faceNormalCone K u := by
  let D := normalPointed K u
  have hu : u ∈ D := (Subset.rfl : exposedFace K u ⊆ exposedFace K u)
  have hle : Submodule.span ℝ (touchingCone K u) ≤ tangentSubspace D u := by
    apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨hw,t,ht,hm⟩ := (mem_touchingCone_iff _ _ _).mp hz
    exact ⟨t,ht,D.add_mem (D.smul_mem ht hu) hw,hm⟩
  refine ⟨fun hx => hle hx,?_⟩
  rintro ⟨t,ht,hp,hm⟩
  have htcone : t • u+w ∈ touchingCone K u := by
    apply (mem_touchingCone_iff _ _ _).mpr
    refine ⟨hp,2*t,by positivity,?_⟩
    convert hm using 1
    module
  have hmem := (Submodule.span ℝ (touchingCone K u)).sub_mem (Submodule.subset_span htcone)
    ((Submodule.span ℝ (touchingCone K u)).smul_mem t (Submodule.subset_span (mem_touchingCone K u)))
  simpa using hmem

theorem touchingCone_add (K L : Body n) (u : Space n) :
    touchingCone (K+L) u = touchingCone K u ∩ touchingCone L u := by
  ext w
  simp only [mem_inter_iff,mem_touchingCone_iff,faceNormalCone_add]
  constructor
  · rintro ⟨⟨hk,hl⟩,t,ht,hk',hl'⟩
    exact ⟨⟨hk,t,ht,hk'⟩,hl,t,ht,hl'⟩
  · rintro ⟨⟨hk,t,ht,hk'⟩,hl,s,hs,hl'⟩
    refine ⟨⟨hk,hl⟩,max t s,ht.trans (le_max_left ..),?_,?_⟩
    · change max t s • u - w ∈ normalPointed K u
      simpa only [sub_eq_add_neg] using raise_bound (D := normalPointed K u)
        (u := u) (x := -w) (Subset.rfl : exposedFace K u ⊆ _) (le_max_left t s)
        (by change t • u + -w ∈ faceNormalCone K u; simpa only [← sub_eq_add_neg] using hk')
    · change max t s • u - w ∈ normalPointed L u
      simpa only [sub_eq_add_neg] using raise_bound (D := normalPointed L u)
        (u := u) (x := -w) (Subset.rfl : exposedFace L u ⊆ _) (le_max_right t s)
        (by change s • u + -w ∈ faceNormalCone L u; simpa only [← sub_eq_add_neg] using hl')

/-- Span commutes with this intersection because the summands share the exposing direction. -/
theorem span_touchingCone_add (K L : Body n) (u : Space n) :
    Submodule.span ℝ (touchingCone (K+L) u) =
      Submodule.span ℝ (touchingCone K u) ⊓ Submodule.span ℝ (touchingCone L u) := by
  ext w
  simp only [Submodule.mem_inf,mem_span_touchingCone_iff,faceNormalCone_add,mem_inter_iff]
  constructor
  · rintro ⟨t,ht,⟨kp,lp⟩,km,lm⟩
    exact ⟨⟨t,ht,kp,km⟩,t,ht,lp,lm⟩
  · rintro ⟨⟨t,ht,kp,km⟩,s,hs,lp,lm⟩
    have raise (B : Body n) (a b : ℝ) (hab : a ≤ b) (v : Space n)
        (hm : a • u+v ∈ faceNormalCone B u) : b • u+v ∈ faceNormalCone B u :=
      raise_bound (D := normalPointed B u) (Subset.rfl : exposedFace B u ⊆ _) hab hm
    refine ⟨max t s,ht.trans (le_max_left ..),⟨raise K _ _ (le_max_left ..) _ kp,
      raise L _ _ (le_max_right ..) _ lp⟩,?_,?_⟩
    · simpa only [sub_eq_add_neg] using raise K _ _ (le_max_left t s) (-w)
        (by simpa only [← sub_eq_add_neg] using km)
    · simpa only [sub_eq_add_neg] using raise L _ _ (le_max_right t s) (-w)
        (by simpa only [← sub_eq_add_neg] using lm)

/-- Every vector perpendicular to the affine hull of a body lies in every touching cone
of that body, including when the exposing direction has a nontrivial face. -/
theorem orthogonal_direction_subset_touchingCone (K : Body n) (u : Space n) :
    ((affineSpan ℝ (K : Set (Space n))).directionᗮ : Set (Space n)) ⊆ touchingCone K u := by
  intro w hw
  let V := (affineSpan ℝ (K : Set (Space n))).direction
  have normal (z : Space n) (hz : z ∈ Vᗮ) : z ∈ faceNormalCone K u := by
    rw [mem_faceNormalCone_iff]
    intro x hx y hy
    have hdiff : y-x ∈ V := by
      dsimp only [V]
      rw [direction_affineSpan]
      exact vsub_mem_vectorSpan ℝ (s := (K : Set (Space n))) hy hx.1
    have hzero := Submodule.inner_left_of_mem_orthogonal hdiff hz
    rw [inner_sub_right,sub_eq_zero] at hzero
    exact hzero.le
  exact (mem_touchingCone_iff _ _ _).mpr ⟨normal _ hw,0,le_rfl,by simpa using normal _ (Vᗮ.neg_mem hw)⟩

/-- A subfamily whose Minkowski sum has affine dimension less than its cardinality
precludes every extreme direction of the reference tuple. -/
theorem extremeDirections_empty_of_dimension {m : ℕ} (C : Fin m → Body n) (I : Finset (Fin m))
    (hI : I.Nonempty)
    (hd : Module.finrank ℝ (affineSpan ℝ ((∑ i ∈ I, C i : Body n) : Set (Space n))).direction < I.card) :
    extremeDirections C = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro u hu
  let K := ∑ i ∈ I, C i
  let V := (affineSpan ℝ (K : Set (Space n))).direction
  have hle : Vᗮ ≤ Submodule.span ℝ (touchingCone K u.val) := fun _ hw =>
    Submodule.subset_span (orthogonal_direction_subset_touchingCone K u.val hw)
  have hl : (Submodule.span ℝ (touchingCone K u.val))ᗮ ≤ V := by
    simpa using Submodule.orthogonal_le hle
  exact (not_le_of_gt hd) ((hu I hI).trans (Submodule.finrank_mono hl))

end AFEquality
