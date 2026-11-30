/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ParabolicSections

/-! Uniform small-height sections for contact sets of a boundary envelope. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter
open scoped Topology

def hasRulingSections (Z : Set (Space 3)) (L : ℝ) (x : Space 3) : Prop :=
  ∃ a ∈ Z, ∃ b ∈ Z, a 1 = -L ∧ b 1 = L ∧ |height a| ≤ (L/64)^2 ∧
    |height b| ≤ (L/64)^2 ∧ chord ((x 1+L)/(2*L)) a b = x

private theorem uniform_contact_simplex_sections {S Ω : Set (Space 3)}
    (hs : IsCompact S) (ho : IsOpen Ω) (hin : S ⊆ Ω) {φ : Space 3 → ℝ}
    (hf : ConvexOn ℝ Ω φ) {L : ℝ} (hL : 0 < L)
    (ends : ∀ y ∈ S, y ∈ symmetricFlatDirections φ 0 →
      y = EuclideanSpace.single (1 : Fin 3) (-2*L) ∨ y = EuclideanSpace.single (1 : Fin 3) (2*L))
    (k : ℕ) :
    ∀ᶠ x in 𝓝 (0 : Space 3), ∀ (p : Space 3 →L[ℝ] ℝ) (v : Fin (k+1) → Space 3)
      (w : Fin (k+1) → ℝ), (∀ j, v j ∈ S ∩ contactSet Ω φ p) → w ∈ stdSimplex ℝ (Fin (k+1)) →
      (∑ j, w j • v j) = x → hasRulingSections (convexHull ℝ S ∩ contactSet Ω φ p) L x := by
  classical
  by_contra fail
  obtain ⟨x,hx,bad⟩ := exists_seq_forall_of_frequently (not_eventually.mp fail)
  push_neg at bad
  choose p v w hv hw hbar no using bad
  let e (h : ℝ) := EuclideanSpace.single (1 : Fin 3) h
  have nzero (s : ℝ) (hs : s ≠ 0) : e s ≠ 0 := by
    intro he
    exact hs (by simpa [e] using congrArg (fun z : Space 3 => z 1) he)
  have seq : Tendsto (fun t => ∑ j, w t j • v t j) atTop (𝓝 (0 : Space 3)) := by simpa only [hbar] using hx
  obtain ⟨ψ,A,B,hψ,hA,hB,hAB⟩ := contact_segments_subsequence hs ho hin hf p v w hv hw
    (nzero _ (by linarith : -2*L ≠ 0)) (nzero _ (by linarith : 2*L ≠ 0)) seq
    (fun y hy h => ends y hy (by simpa using h))
  have tA : Tendsto (fun t => A t 1) atTop (𝓝 (-2*L)) := by
    simpa [e,Function.comp_def] using ((PiLp.continuous_apply 2 _ 1).tendsto _).comp hA
  have tB : Tendsto (fun t => B t 1) atTop (𝓝 (2*L)) := by
    simpa [e,Function.comp_def] using ((PiLp.continuous_apply 2 _ 1).tendsto _).comp hB
  have limMinus := section_height_limit hL hA hB (-L)
  have limPlus := section_height_limit hL hA hB L
  have eps : 0 < (L/64)^2 := by positivity
  obtain ⟨t,⟨aZ,bZ,yseg⟩,al,bh,smallA,smallB⟩ := (hAB.and
    ((tA.eventually_lt_const (show -2*L < -L by linarith)).and
    ((tB.eventually_const_lt (show L < 2*L by linarith)).and
    ((limMinus.eventually_lt_const eps).and (limPlus.eventually_lt_const eps))))).exists
  let Z := convexHull ℝ S ∩ contactSet Ω φ (p (ψ t))
  have cv : Convex ℝ Z := (convex_convexHull ℝ S).inter (convex_contactSet hf _)
  have sep : A t 1 < B t 1 := by linarith
  rw [hbar] at yseg
  exact no (ψ t) ⟨_,sectionPoint_mem cv aZ bZ al.le (by linarith) sep,
    _,sectionPoint_mem cv aZ bZ (by linarith) bh.le sep,sectionPoint_coordinate _ sep.ne',
    sectionPoint_coordinate _ sep.ne',smallA.le,smallB.le,interpolate_sections hL sep yseg⟩

/-- Uniform cross sections for every supporting covector, with compact boundary
generation supplied by the envelope itself. -/
theorem envelope_ruling_sections {S Ω : Set (Space 3)} (hs : IsCompact S)
    (ho : IsOpen Ω) (hin : convexHull ℝ S ⊆ Ω) {φ : Space 3 → ℝ}
    (hf : ConvexOn ℝ Ω φ) (env : EqOn φ (boundaryEnvelope S φ) (convexHull ℝ S))
    {L : ℝ} (hL : 0 < L)
    (ends : ∀ y ∈ S, y ∈ symmetricFlatDirections φ 0 →
      y = EuclideanSpace.single (1 : Fin 3) (-2*L) ∨ y = EuclideanSpace.single (1 : Fin 3) (2*L)) :
    ∀ᶠ x in 𝓝 (0 : Space 3), ∀ p, x ∈ convexHull ℝ S ∩ contactSet Ω φ p →
      hasRulingSections (convexHull ℝ S ∩ contactSet Ω φ p) L x := by
  have sub := (subset_convexHull ℝ S).trans hin
  have each (k : Fin 4) := uniform_contact_simplex_sections hs ho sub hf hL ends k.val
  filter_upwards [eventually_all.mpr each] with x hx
  intro p hp
  obtain ⟨k,hl,v,w,mem,_,pos,sum,bar⟩ := envelope_contact_simplex hs hin
    ((hf.continuousOn ho).mono sub) env hp
  cases k with
  | zero => simp at sum
  | succ k =>
    exact hx ⟨k,by omega⟩ p v w mem ⟨fun j => (pos j).le,sum⟩ bar

end AFEquality.Parabolic
