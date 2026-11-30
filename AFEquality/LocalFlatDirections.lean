/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ParabolicContacts

/-! Intrinsic flat direction spaces of a finite convex function on an open
domain, including restriction to a smaller open neighborhood. -/

noncomputable section
namespace AFEquality
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The directions of line germs through a point of a convex set. -/
def lineGerms (C : Set E) (hC : Convex ℝ C) (x : E) (hx : x ∈ C) : Submodule ℝ E where
  carrier := {d | ∀ᶠ t : ℝ in 𝓝 0, x + t • d ∈ C}
  zero_mem' := by simp [hx]
  add_mem' := by
    intro u v hu hv
    have dil : Tendsto (fun t : ℝ => 2*t) (𝓝 0) (𝓝 0) := by
      have c : Continuous (fun t : ℝ => 2*t) := by fun_prop
      simpa using c.tendsto 0
    filter_upwards [dil hu,dil hv] with t h₁ h₂
    change x+(2*t) • u ∈ C at h₁
    change x+(2*t) • v ∈ C at h₂
    have h := hC h₁ h₂ (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
    convert h using 1
    module
  smul_mem' := by
    intro c d hd
    have dil : Tendsto (fun t : ℝ => t*c) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => t*c) := by fun_prop
      simpa using hc.tendsto 0
    filter_upwards [dil hd] with t ht
    change x+(t*c) • d ∈ C at ht
    simpa only [mul_smul] using ht

theorem mem_lineGerms_iff (C : Set E) (hC : Convex ℝ C) (x : E) (hx : x ∈ C) (d : E) :
    d ∈ lineGerms C hC x hx ↔ ∃ t : ℝ, 0 < t ∧ x+t • d ∈ C ∧ x-t • d ∈ C := by
  change (∀ᶠ t : ℝ in 𝓝 0, x+t • d ∈ C) ↔ _
  constructor
  · intro h
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp h
    have h₁ : r/2 ∈ Metric.ball (0:ℝ) r := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
      linarith
    have h₂ : -(r/2) ∈ Metric.ball (0:ℝ) r := by simpa [Metric.mem_ball,Real.dist_eq] using h₁
    exact ⟨r/2,by positivity,hball h₁,by simpa [sub_eq_add_neg] using hball h₂⟩
  · rintro ⟨s,hs,hp,hm⟩
    let l : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x (x+d)
    have eq (t : ℝ) : l t = x+t • d := by
      simp [l,AffineMap.lineMap_apply_module',add_comm]
    have ord := (hC.affine_preimage l).ordConnected
    have hi : s ∈ l ⁻¹' C := by simpa [eq] using hp
    have lo : -s ∈ l ⁻¹' C := by simpa [eq,sub_eq_add_neg] using hm
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hs) hs] with t ht
    rw [← eq]
    exact ord.out lo hi ⟨ht.1.le,ht.2.le⟩

/-- The domain-sensitive midpoint condition uses endpoints in the convexity
domain. It agrees with the global condition on the whole space. -/
def flatDirectionsOn (Ω : Set E) (φ : E → ℝ) (x : E) :=
  {d | ∃ t : ℝ, 0 < t ∧ x+t • d ∈ Ω ∧ x-t • d ∈ Ω ∧ φ (x+t • d)+φ (x-t • d)=2*φ x}

theorem flatDirectionsOn_univ (φ : E → ℝ) (x : E) :
    flatDirectionsOn univ φ x = symmetricFlatDirections φ x := by
  ext d
  simp [flatDirectionsOn,symmetricFlatDirections]

/-- The midpoint condition is equivalent to a line germ in the contact set of
any one subgradient. -/
theorem flatDirectionsOn_eq_lineGerms {Ω : Set E} {φ : E → ℝ} (hf : ConvexOn ℝ Ω φ)
    {x : E} (hx : x ∈ Ω) {p : E →L[ℝ] ℝ} (hp : p ∈ subgradOn Ω φ x) :
    flatDirectionsOn Ω φ x = (lineGerms (Parabolic.contactSet Ω φ p) (Parabolic.convex_contactSet hf p)
      x ⟨hx,hp⟩ : Set E) := by
  ext d
  rw [SetLike.mem_coe,mem_lineGerms_iff]
  constructor
  · rintro ⟨t,ht,ha,hb,e⟩
    have lo := hp (x+t • d) ha
    have hi := hp (x-t • d) hb
    simp only [map_sub,map_add,map_smul,smul_eq_mul] at lo hi
    have contact {z : E} (hz : z ∈ Ω) (eq : φ z=φ x+p z-p x) : z ∈ Parabolic.contactSet Ω φ p := by
      refine ⟨hz,fun y hy => ?_⟩
      have H := hp y hy
      rw [map_sub] at H ⊢
      linarith
    refine ⟨t,ht,contact ha ?_,contact hb ?_⟩ <;>
      simp only [map_add,map_sub,map_smul,smul_eq_mul] <;> linarith
  · rintro ⟨t,ht,a,b⟩
    have hx' : x ∈ Parabolic.contactSet Ω φ p := ⟨hx,hp⟩
    have plus := Parabolic.contact_intercept a hx'
    have minus := Parabolic.contact_intercept b hx'
    simp only [map_sub,map_add,map_smul,smul_eq_mul] at plus minus
    exact ⟨t,ht,a.1,b.1,by linarith⟩

/-- Restricting to an open neighborhood preserves the direction space. -/
theorem flatDirectionsOn_restrict {Ω U : Set E} {φ : E → ℝ} (ho : IsOpen Ω) (hf : ConvexOn ℝ Ω φ)
    (hu : IsOpen U) (sub : U ⊆ Ω) {x : E} (hx : x ∈ U) :
    flatDirectionsOn U φ x = flatDirectionsOn Ω φ x := by
  obtain ⟨p,hp⟩ := subgradOn_nonempty ho hf (sub hx)
  ext d
  constructor
  · rintro ⟨t,ht,ha,hb,e⟩
    exact ⟨t,ht,sub ha,sub hb,e⟩
  · intro h
    rw [flatDirectionsOn_eq_lineGerms hf (sub hx) hp] at h
    change ∀ᶠ t : ℝ in 𝓝 0, x+t • d ∈ Parabolic.contactSet Ω φ p at h
    have c : Continuous (fun t : ℝ => x+t • d) := by fun_prop
    have o : ∀ᶠ t : ℝ in 𝓝 0, x+t • d ∈ U := (c.tendsto 0) (by simpa using hu.mem_nhds hx)
    let CC := Parabolic.contactSet Ω φ p
    have both : ∀ᶠ t : ℝ in 𝓝 0, x+t • d ∈ CC ∩ U := h.and o
    have refl : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
    obtain ⟨t,⟨ha,hb⟩,ht⟩ := (((both.and (refl both)).filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
    have hminus : x-t • d ∈ CC ∩ U := by simpa [sub_eq_add_neg] using hb
    have h₀ : x ∈ CC := ⟨sub hx,hp⟩
    have p₁ := Parabolic.contact_intercept (show x+t • d ∈ Parabolic.contactSet Ω φ p from ha.1) h₀
    have p₂ := Parabolic.contact_intercept (show x-t • d ∈ Parabolic.contactSet Ω φ p from hminus.1) h₀
    simp only [map_sub,map_add,map_smul,smul_eq_mul] at p₁ p₂
    exact ⟨t,ht,ha.2,hminus.2,by linarith⟩

end AFEquality
