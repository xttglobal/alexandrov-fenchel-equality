/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RawNoGapPatchPropagation
import AFEquality.RawNoGapPatchGrid
import AFEquality.RuledEnvelopeQuadric

/-! Recenter a selected patch, permute the odd and double
entries, and transport the resulting projective quadric back to the
three original functions. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module Filter RuledQuadric Extrusion
open scoped Topology

private def shiftMap (x : Space 3) := gapPageFrame x (LinearIsometryEquiv.refl ℝ (Space 3))

@[simp] private theorem shiftMap_apply (x z : Space 3) : shiftMap x z=x+z := by simp [shiftMap]

private theorem extreme_permute {Ω : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ} {x : Space 3}
    (σ : Equiv.Perm (Fin 3)) : extremeOn Ω (F ∘ σ) x ↔ extremeOn Ω F x := by
  have re (H : Fin 3 → Space 3 → ℝ) (p : Equiv.Perm (Fin 3)) (h : extremeOn Ω H x) : extremeOn Ω (H ∘ p) x := by
    intro I ni
    have mapped := h (I.map p.toEmbedding) ni.map
    rwa [Finset.sum_map I p.toEmbedding H,Finset.card_map] at mapped
  refine ⟨fun h => ?_,re F σ⟩
  simpa [Function.comp_def] using re (F ∘ σ) σ.symm h

private theorem shift_span {Ω : Set (Space 3)} {f : Space 3 → ℝ} (x z d : Space 3) :
    d∈gapFlatSpace ((shiftMap x) ⁻¹' Ω) (f ∘ shiftMap x) z ↔ d∈gapFlatSpace Ω f (shiftMap x z) := by
  simpa [shiftMap] using
    gapFlatSpace_frame_iff (Ω:=Ω) (f:=f) x (LinearIsometryEquiv.refl ℝ _) z d

/-- The pre-normalization geometric input on a centered saturated ball
with the odd entry at index zero. -/
def RawCenteredQuadricExistence : Prop :=
  ∀ {Ω F R r}, GapNullBall Ω F 0 R → 0<r → 3*r≤R → extremeOn Ω F 0 →
    (∀ z∈ball (0 : Space 3) r, extremeOn Ω F z → fixedDoublePair Ω F z) →
    (∀ z∈ball (0 : Space 3) r, extremeOn Ω F z → ∀ j y, y∈ball (0 : Space 3) r →
      y∈gapRuling Ω (F j) z → extremeOn Ω F y) → ∃ M O z, ExtremeQuadricPatch Ω (ball 0 r) F M O z

/-- Undo a translation and entry permutation for an entire open
quadric patch, including the germs of every original flat line. -/
private theorem lift_shifted_patch {Ω D : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ}
    (x : Space 3) (σ : Equiv.Perm (Fin 3)) {r : ℝ}
    (inside : ball x r⊆D) (insideΩ : ball x r⊆Ω)
    (exts : ∀ z∈(shiftMap x) ⁻¹' Ω, extremeOn ((shiftMap x) ⁻¹' Ω) (fun j => F (σ j) ∘ shiftMap x) z ↔
      extremeOn Ω F (shiftMap x z)) {M O z}
    (patch : ExtremeQuadricPatch ((shiftMap x) ⁻¹' Ω) (ball 0 r) (fun j => F (σ j) ∘ shiftMap x) M O z) :
    ∃ M' O' z', ExtremeQuadricPatch Ω D F M' O' z' := by
  let e := shiftMap x
  let T := (affineHomogeneous e.symm.toAffineEquiv).trans M
  have form (y : Space 3) : splitForm (T (e y,1))=splitForm (M (y,1)) := by simp [T]
  have domain y (yi : y∈O) : e y∈ball x r := by simpa [e,shiftMap_apply,dist_eq_norm] using patch.inside yi
  refine ⟨T,e '' O,e z,⟨e.toHomeomorph.isOpenMap _ patch.open_patch,?_,⟨z,patch.marked,rfl⟩,
    (form z).trans patch.quadric,?_,?_⟩⟩
  · rintro y ⟨v,vi,rfl⟩; exact inside (domain v vi)
  · rintro y ⟨v,vi,rfl⟩ level
    exact (exts v (insideΩ (domain v vi))).mp (patch.extreme v vi ((form v).symm.trans level))
  · rintro y ⟨v,vi,rfl⟩ level j d flat
    let k := σ.symm j
    have jk : σ k=j := σ.apply_symm_apply _
    have pulled : d∈flatDirectionsOn (e ⁻¹' Ω) (F (σ k) ∘ e) v := by
      obtain ⟨h,hp,plus,minus,mid⟩ := flat
      have p : e (v+h • d)=e v+h • d := by simp [e,add_assoc]
      have m : e (v-h • d)=e v-h • d := by simp [e,add_sub_assoc]
      refine ⟨h,hp,?_,?_,by simpa only [Function.comp_apply,jk,p,m] using mid⟩
      · change e (v+h • d)∈Ω
        rwa [p]
      · change e (v-h • d)∈Ω
        rwa [m]
    filter_upwards [patch.flat_lines v vi ((form v).symm.trans level) k d pulled] with h hit
    have shift : e v+h • d=e (v+h • d) := by simp [e,add_assoc]
    rw [shift,form]
    exact hit

/-- Original-function quadric patch on every fixed-pair null ball,
using only the projective extraction on a centered saturated ball. -/
theorem GapRulingWindow.quadric_of_centered_extraction {Ω F b R} {S : GapNullBall Ω F b R}
    (W : GapRulingWindow S) (base : extremeOn Ω F b) (extract : RawCenteredQuadricExistence) :
    ∃ M O z, ExtremeQuadricPatch Ω (ball b R) F M O z := by
  obtain ⟨x,_,xe,s,sp,fit,nogap⟩ := W.raw_no_gap_patch base W.positive
  let ρ := s/2
  let r := s/8
  have rp : 0<r := by dsimp [r]; positivity
  have pp : 0<ρ := half_pos sp
  have small : 3*r≤ρ := by dsimp [r,ρ]; linarith
  have domain := (closedBall_subset_ball (x:=x) (half_lt_self sp)).trans (fit.trans W.inside)
  let S' := S.subball pp domain
  let σ := W.permutation
  let e := shiftMap x
  let H := fun j => F (σ j) ∘ e
  let U := e ⁻¹' Ω
  let reordered : GapNullBall Ω (F ∘ σ) x ρ := ⟨pp,S.open_domain,S'.contains,fun j => S.convex _,
    (mixedMass_permute Ω (ball x ρ) F σ).trans S'.nullity⟩
  obtain ⟨chart,exmap⟩ := reordered.in_frame e
  have center : e.symm x=0 := e.injective (by simp [e])
  rw [center] at chart
  have smallN : ball x r⊆ball x s := ball_subset_ball (by dsimp [r]; linarith)
  have phys (z) (zi : z∈ball (0 : Space 3) r) : e z∈ball x r := by simpa [e,dist_eq_norm] using zi
  have exts (z) (zi : z∈U) : extremeOn U H z ↔ extremeOn Ω F (e z) := (exmap z zi).trans (extreme_permute σ)
  have inΩ : ball x r⊆Ω := (smallN.trans (fit.trans W.inside)).trans (ball_subset_closedBall.trans S.contains)
  have hb : extremeOn U H 0 := (exts _ (inΩ (phys _ (mem_ball_self rp)))).mpr (by simpa [e] using xe)
  have labels (z) (zi : z∈ball (0 : Space 3) r) (ze : extremeOn U H z) : fixedDoublePair U H z := by
    have pair := W.labels _ (fit (smallN (phys _ zi))) ((exts z (inΩ (phys _ zi))).mp ze)
    have eq (j k : Fin 3) : gapFlatSpace U (H j) z=gapFlatSpace U (H k) z ↔
        gapFlatSpace Ω (F (σ j)) (e z)=gapFlatSpace Ω (F (σ k)) (e z) := by
      rw [SetLike.ext_iff,SetLike.ext_iff]
      simp only [U,H,e,shift_span]
    exact ⟨(eq 1 2).mpr pair.1,fun same => pair.2 ((eq 0 1).mp same)⟩
  have lines (z) (zi : z∈ball (0 : Space 3) r) (ze : extremeOn U H z) (j : Fin 3) (y)
      (yi : y∈ball (0 : Space 3) r) (yl : y∈gapRuling U (H j) z) : extremeOn U H y := by
    apply (exts y (inΩ (phys _ yi))).mpr
    apply nogap _ (smallN (phys _ zi)) ((exts z (inΩ (phys _ zi))).mp ze) (σ j) _ (smallN (phys _ yi))
    apply AffineSubspace.mem_mk'.mpr
    have same : e y-e z=y-z := by simp only [e,shiftMap_apply]; abel
    change e y-e z∈gapFlatSpace Ω (F (σ j)) (e z)
    rw [same]
    exact (shift_span x z (y-z)).mp (AffineSubspace.mem_mk'.mp yl)
  obtain ⟨M,O,z,patch⟩ := extract chart rp small hb labels lines
  exact lift_shifted_patch x σ (smallN.trans (fit.trans W.inside)) inΩ exts patch

/-- The pre-envelope step of the normalized-envelope construction, for the
original functions. Pair exclusion and the centered projective extraction
are applied to the original null ball, prior to any replacement. -/
theorem raw_quadric_for_normalization (pairs : NullExtremePairAlternative) (extract : RawCenteredQuadricExistence)
    (F : Fin 3 → Space 3 → ℝ) (cv : ∀ j, ConvexOn ℝ univ (F j))
    (b : Space 3) (base : b∈functionExtremePoints F) (R : ℝ) (rp : 0<R)
    (zero : mixedMongeAmpereMass univ (ball b R) F=0) :
    ∃ M O z, ExtremeQuadricPatch univ (ball b R) F M O z := by
  let S : GapNullBall univ F b R := ⟨rp,isOpen_univ,subset_univ _,cv,zero⟩
  have ex : extremeOn univ F b := by
    intro I hi
    rw [flatDirectionsOn_univ]
    exact base I hi
  obtain ⟨W⟩ := S.ruling_window ex (by
    intro z zi ze
    rcases pairs univ isOpen_univ F cv b R rp (subset_univ _) zero z zi ze with h|h|h
    · exact ⟨0,1,by decide,h⟩
    · exact ⟨0,2,by decide,h⟩
    · exact ⟨1,2,by decide,h⟩)
  exact W.quadric_of_centered_extraction ex extract

end AFEquality.Parabolic
