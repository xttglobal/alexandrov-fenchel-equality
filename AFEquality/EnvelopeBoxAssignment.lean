/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ParabolicBoxMap

/-! Horizontal coordinate exchange in the parabolic box. The ruling
exclusion can be applied to each of the three original entries. -/

noncomputable section
namespace AFEquality.Parabolic
open Set

theorem boundaryEnvelope_pullback {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (e : E ≃ₗ[ℝ] V) (S : Set V) (φ : V → ℝ) (x : E) :
    boundaryEnvelope (e ⁻¹' S) (φ ∘ e) x = boundaryEnvelope S φ (e x) := by
  let A := e.prodCongr (LinearEquiv.refl ℝ ℝ)
  have image : A '' boundaryGraphHull (e ⁻¹' S) (φ ∘ e) = boundaryGraphHull S φ := by
    change A.toLinearMap '' convexHull ℝ _ = convexHull ℝ _
    rw [LinearMap.image_convexHull,Set.image_image]
    congr 1
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨e v,hv,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      refine ⟨e.symm v,by simpa using hv,?_⟩
      change (e (e.symm v),φ (e (e.symm v)))=(v,φ v)
      rw [e.apply_symm_apply]
  unfold boundaryEnvelope
  congr 1
  ext r
  change (x,r) ∈ boundaryGraphHull (e ⁻¹' S) (φ ∘ e) ↔ (e x,r) ∈ boundaryGraphHull S φ
  rw [← image]
  exact (A.injective.mem_set_image (a := (x,r))).symm

def swapHorizontal : Space 3 ≃ₗᵢ[ℝ] Space 3 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0:Fin 3) 1)

theorem swap_coord (x : Space 3) : swapHorizontal x 0 = x 1 ∧
    swapHorizontal x 1 = x 0 ∧ swapHorizontal x 2 = x 2 := by
  exact ⟨rfl,rfl,rfl⟩

theorem swap_twice (x : Space 3) : swapHorizontal (swapHorizontal x) = x := by
  ext i
  fin_cases i <;> rfl

private theorem swap_chord (s : ℝ) (a b : Space 3) :
    swapHorizontal (chord s a b) = chord s (swapHorizontal a) (swapHorizontal b) := by
  simp only [chord,map_add,map_smul]

private theorem swap_flat {φ : Space 3 → ℝ} {y : Space 3}
    (mem : y ∈ symmetricFlatDirections (φ ∘ swapHorizontal) 0) :
    swapHorizontal y ∈ symmetricFlatDirections φ 0 := by
  obtain ⟨t,ht,eq⟩ := mem
  exact ⟨t,ht,by simpa [Function.comp_def] using eq⟩

/-- The second lateral and the vertical pair for an entry with its ruling
along the first coordinate. The compact generating set and the original
convexity domain may be asymmetric. -/
theorem envelope_no_exchanged_crossing {S Ω : Set (Space 3)} (hs : IsCompact S)
    (ho : IsOpen Ω) (hin : convexHull ℝ S ⊆ Ω) (origin : (0 : Space 3) ∈ interior (convexHull ℝ S))
    {φ : Space 3 → ℝ} (hf : ConvexOn ℝ Ω φ) (env : EqOn φ (boundaryEnvelope S φ) (convexHull ℝ S))
    {L : ℝ} (hL : 0 < L)
    (ends : ∀ y ∈ S, y ∈ symmetricFlatDirections φ 0 →
      y = EuclideanSpace.single (0 : Fin 3) (-2*L) ∨ y = EuclideanSpace.single (0 : Fin 3) (2*L))
    (ruling : ∀ a ∈ interior (convexHull ℝ S), ∀ b ∈ interior (convexHull ℝ S),
      ∀ s ∈ Ioo (0:ℝ) 1, height (chord s a b) = 0 →
        (∀ t ∈ Icc (0:ℝ) 1, φ (chord t a b) = (1-t)*φ a+t*φ b) → sameRuling a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r, 0 < r → r ≤ δ → ∀ p, ∀ x ∈ parabolicBox r, ∀ y ∈ parabolicBox r,
      x ∈ contactSet Ω φ p → y ∈ contactSet Ω φ p →
      (x 1 = -r → y 1 = r → False) ∧ (x 2 = -(2*r^2) → y 2 = 2*r^2 → False) := by
  let e := swapHorizontal
  let T := e ⁻¹' S
  have hull : convexHull ℝ T = e ⁻¹' convexHull ℝ S := by
    apply Set.image_injective.mpr e.injective
    change e.toLinearEquiv.toLinearMap '' convexHull ℝ T = e '' (e ⁻¹' convexHull ℝ S)
    rw [LinearMap.image_convexHull,e.surjective.image_preimage]
    exact congrArg (convexHull ℝ) (e.surjective.image_preimage S)
  have inter : interior (convexHull ℝ T) = e ⁻¹' interior (convexHull ℝ S) := by
    rw [hull]
    exact (e.toHomeomorph.preimage_interior _).symm
  have origin' : (0 : Space 3) ∈ interior (convexHull ℝ T) := by rw [inter]; simpa using origin
  have inc : convexHull ℝ T ⊆ e ⁻¹' Ω := by rw [hull]; exact preimage_mono hin
  have env' : EqOn (φ ∘ e) (boundaryEnvelope T (φ ∘ e)) (convexHull ℝ T) := by
    intro x hx
    rw [hull] at hx
    exact (env hx).trans (boundaryEnvelope_pullback e.toLinearEquiv S φ x).symm
  have ends' (y : Space 3) (hy : y ∈ T) (flat : y ∈ symmetricFlatDirections (φ ∘ e) 0) :
      y = EuclideanSpace.single (1 : Fin 3) (-2*L) ∨ y = EuclideanSpace.single (1 : Fin 3) (2*L) := by
    have sw (s : ℝ) : e (EuclideanSpace.single (0:Fin 3) s) = EuclideanSpace.single 1 s := by
      exact EuclideanSpace.piLpCongrLeft_single (Equiv.swap (0 : Fin 3) 1) 0 s
    rcases ends (e y) hy (swap_flat flat) with l | h
    · exact Or.inl ((swap_twice y).symm.trans ((congrArg e l).trans (sw _)))
    · exact Or.inr ((swap_twice y).symm.trans ((congrArg e h).trans (sw _)))
  have height' (x : Space 3) : height (e x)=height x := by
    unfold height; rw [(swap_coord x).1,(swap_coord x).2.1,(swap_coord x).2.2,mul_comm]
  have rule {a b : Space 3} (h : sameRuling (e a) (e b)) : sameRuling a b := by
    unfold sameRuling at h ⊢
    rw [(swap_coord a).1,(swap_coord a).2.1,(swap_coord a).2.2,
      (swap_coord b).1,(swap_coord b).2.1,(swap_coord b).2.2] at h
    exact h.symm
  have transport {a : Space 3} (ha : a ∈ interior (convexHull ℝ T)) : e a ∈ interior (convexHull ℝ S) := by
    rwa [inter] at ha
  obtain ⟨δ,hd,lower⟩ := envelope_no_ruling_crossing (e.toHomeomorph.isCompact_preimage.mpr hs)
    (ho.preimage e.continuous) inc origin' (hf.comp_linearMap e.toLinearEquiv.toLinearMap) env' hL ends'
    (fun a ha b hb s hs hz aff => rule (ruling (e a) (transport ha) (e b) (transport hb) s hs
      (by rw [← swap_chord,height',hz]) (fun t ht => by rw [← swap_chord]; exact aff t ht)))
  refine ⟨δ,hd,?_⟩
  intro r hr hh p x bx y by' cx cy
  have box (a : Space 3) (ha : a ∈ parabolicBox r) : e a ∈ parabolicBox r :=
    ⟨ha.2.1,ha.1,ha.2.2⟩
  let q := p.comp e.toContinuousLinearMap
  have contact (a : Space 3) (ca : a ∈ contactSet Ω φ p) : e a ∈ contactSet (e ⁻¹' Ω) (φ ∘ e) q := by
    refine ⟨by change e (e a) ∈ Ω; rw [swap_twice]; exact ca.1,?_⟩
    intro z hz
    change φ (e (e a))+p (e (z-e a)) ≤ φ (e z)
    rw [map_sub,swap_twice]
    exact ca.2 _ hz
  exact lower r hr hh q (e x) (box x bx) (e y) (box y by') (contact x cx) (contact y cy)

end AFEquality.Parabolic
