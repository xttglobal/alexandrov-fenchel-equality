/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.EnvelopeGluing

/-! Splitting a convex function across an affine hyperplane on which it
agrees with a supporting affine function. Each half of the nonnegative
deficit, extended by zero, is convex on the original convexity domain. -/

noncomputable section
namespace AFEquality.Extrusion
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def planePositivePart (n : E →L[ℝ] ℝ) (b : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  if b < n x then f x else 0

theorem convexOn_planePositivePart {Ω : Set E} (ho : IsOpen Ω) {f : E → ℝ} (hf : ConvexOn ℝ Ω f)
    (n : E →L[ℝ] ℝ) (b : ℝ) (nonneg : ∀ x ∈ Ω, 0 ≤ f x) (zero : ∀ x ∈ Ω, n x=b → f x=0) :
    ConvexOn ℝ Ω (planePositivePart n b f) := by
  let g := planePositivePart n b f
  have supports (x : E) (hx : x ∈ Ω) : (subgradOn Ω g x).Nonempty := by
    by_cases pos : b < n x
    · obtain ⟨p,hp⟩ := subgradOn_nonempty ho hf hx
      refine ⟨p,?_⟩
      intro y hy
      change g x+p (y-x) ≤ g y
      rw [show g x=f x from if_pos pos]
      rcases lt_trichotomy (n y) b with neg | bd | posY
      · rw [show g y=0 from if_neg (not_lt_of_ge neg.le)]
        let z (t : ℝ) := (1-t) • x+t • y
        have ct : Continuous (fun t : ℝ => -n (z t)) := by dsimp [z]; fun_prop
        obtain ⟨t,ht,atZ⟩ := intermediate_value_Ioo (a := (0:ℝ)) (b := 1) zero_le_one
          ct.continuousOn (show -b ∈ Ioo (-n (z 0)) (-n (z 1)) by simpa [z] using And.intro pos neg)
        have inZ : z t ∈ Ω := hf.1 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
        have atZero := zero (z t) inZ (neg_injective atZ)
        have bound := hp (z t) inZ
        have ev : p (z t-x)=t*p (y-x) := by simp [z,map_sub]; ring
        rw [ev,atZero] at bound
        apply (mul_le_mul_iff_of_pos_left ht.1).mp
        nlinarith only [bound,mul_nonneg (sub_nonneg.mpr ht.2.le) (nonneg x hx)]
      · simpa [g,planePositivePart,bd,zero y hy bd] using hp y hy
      · simpa [g,planePositivePart,posY] using hp y hy
    · refine ⟨0,?_⟩
      intro y hy
      change g x+(0 : E →L[ℝ] ℝ) (y-x) ≤ g y
      by_cases posY : b < n y <;> simp [g,planePositivePart,pos,posY,nonneg y hy]
  refine ⟨hf.1,?_⟩
  intro x hx y hy a b ha hb he
  let z := a • x+b • y
  obtain ⟨p,hp⟩ := supports z (hf.1 hx hy ha hb he)
  have l := mul_le_mul_of_nonneg_left (hp x hx) ha
  have r := mul_le_mul_of_nonneg_left (hp y hy) hb
  have eq : p z=a*p x+b*p y := by simp [z]
  simp only [map_sub] at l r
  change g z ≤ a*g x+b*g y
  nlinarith only [l,r,eq,congrArg (fun t : ℝ => t*g z) he,congrArg (fun t : ℝ => t*p z) he]

/-- On the whole domain the old entry is the sum of two convex entries.
On each open side, the opposite deficit vanishes identically. -/
theorem split_at_flat_plane {Ω : Set E} (ho : IsOpen Ω) {f : E → ℝ} (hf : ConvexOn ℝ Ω f)
    (n p : E →L[ℝ] ℝ) (b c : ℝ) (minor : ∀ x ∈ Ω, p x+c ≤ f x)
    (flat : ∀ x ∈ Ω, n x=b → f x=p x+c) :
    ∃ F G : E → ℝ, ConvexOn ℝ Ω F ∧ ConvexOn ℝ Ω G ∧
      (∀ x ∈ Ω, F x+G x=f x) ∧
      (∀ x ∈ Ω, b < n x → F x=f x) ∧ (∀ x ∈ Ω, n x < b → F x=p x+c) := by
  let α (x : E) := p x+c
  let h (x : E) := f x-α x
  have lo (x : E) (hx : x ∈ Ω) : 0 ≤ h x := sub_nonneg.mpr (minor x hx)
  have seam (x : E) (hx : x ∈ Ω) (e : n x=b) : h x=0 := sub_eq_zero.mpr (flat x hx e)
  have lin : ConvexOn ℝ Ω α ∧ ConcaveOn ℝ Ω α := by
    constructor <;> refine ⟨hf.1,?_⟩ <;> intro x _ y _ s t hs ht sum <;>
      simp only [α,map_add,map_smul,smul_eq_mul] <;> nlinarith only [congrArg (fun z : ℝ => z*c) sum]
  have hconv : ConvexOn ℝ Ω h := hf.sub lin.2
  have pos := convexOn_planePositivePart ho hconv n b lo seam
  have neg := convexOn_planePositivePart ho hconv (-n) (-b) lo (fun x hx e => seam x hx (neg_injective e))
  refine ⟨fun x => planePositivePart n b h x+α x,planePositivePart (-n) (-b) h,pos.add lin.1,neg,?_,?_,?_⟩
  · intro x hx
    rcases lt_trichotomy (n x) b with lt | eq | gt
    · simp [planePositivePart,lt,lt.asymm,h]
    · simp [planePositivePart,eq,seam x hx eq,α,flat x hx eq]
    · simp [planePositivePart,gt,gt.asymm,h]
  · intro x _ gt; simp [planePositivePart,gt,h]
  · intro x _ lt; simp [planePositivePart,lt.asymm,α]

end AFEquality.Extrusion
