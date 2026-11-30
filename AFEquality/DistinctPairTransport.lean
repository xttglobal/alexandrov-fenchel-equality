/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RawNoGapPatchPropagation
import AFEquality.GapLengthRawPhysicalFrame
import AFEquality.RuledEnvelopeNormalForm

/-! The pointwise centered pair exclusion suffices for every compactly
contained null ball in the original convexity domain. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric RuledQuadric

theorem nullExtremePairAlternative_of_centered
    (exclude : ∀ {Ω : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ} {r : ℝ}, GapNullBall Ω F 0 r →
      extremeOn Ω F 0 → ¬Function.Injective (fun j => gapFlatSpace Ω (F j) 0)) :
    NullExtremePairAlternative := by
  intro Ω op F cv a R hp inc zero x near ex
  let T (j : Fin 3) := gapFlatSpace Ω (F j) x
  change T 0=T 1 ∨ T 0=T 2 ∨ T 1=T 2
  by_contra missing
  have inj : Function.Injective T := by
    intro j k eq
    have rev := eq.symm
    fin_cases j <;> fin_cases k <;> first | rfl | exfalso; apply missing; tauto
  let S : GapNullBall Ω F a R := ⟨hp,op,inc,cv,zero⟩
  let r := (R-dist x a)/2
  have rp : 0<r := by dsimp [r]; linarith [mem_ball.mp near]
  have room : closedBall x r⊆ball a R := fun z hz => (dist_triangle z x a).trans_lt
    (by dsimp [r] at hz; linarith [mem_closedBall.mp hz,mem_ball.mp near])
  let e := gapPageFrame x (LinearIsometryEquiv.refl ℝ (Space 3))
  have center : e 0=x := by simp [e]
  obtain ⟨shift,exts⟩ := (S.subball rp room).in_frame e
  have at0 : e.symm x=0 := e.injective ((e.apply_symm_apply x).trans center.symm)
  rw [at0] at shift
  have domain : (0 : Space 3)∈e ⁻¹' Ω := by
    change e 0∈Ω
    rw [center]
    exact inc (ball_subset_closedBall (room (mem_closedBall_self rp.le)))
  have ext0 := (exts 0 domain).mpr (center.symm ▸ ex)
  apply exclude shift ext0
  have flats (j : Fin 3) : gapFlatSpace (e ⁻¹' Ω) (F j ∘ e) 0=T j := by
    ext v
    have test := gapFlatSpace_frame_iff (Ω:=Ω) (f:=F j) x (LinearIsometryEquiv.refl ℝ _) 0 v
    change v∈gapFlatSpace (e ⁻¹' Ω) (F j ∘ e) 0 ↔ v∈gapFlatSpace Ω (F j) (x+0) at test
    simpa only [add_zero] using test
  intro j k eq
  exact inj ((flats j).symm.trans (eq.trans (flats k)))

end AFEquality.Parabolic
