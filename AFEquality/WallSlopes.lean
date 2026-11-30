/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.DenseFlatProbes

/-! The subdifferential on an affine hyperplane patch is a segment in the
dual normal direction. This includes both kinked entries at a common flat. -/

noncomputable section
namespace AFEquality.Separator
open Set Metric Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem subgradients_agree_on_flat {Ω : Set E} {φ : E → ℝ} {x d : E}
    (flat : d ∈ flatDirectionsOn Ω φ x) {p q : E →L[ℝ] ℝ}
    (hp : p ∈ subgradOn Ω φ x) (hq : q ∈ subgradOn Ω φ x) : p d = q d := by
  obtain ⟨t,ht,ha,hb,eq⟩ := flat
  have lower (f : E →L[ℝ] ℝ) (hf : f ∈ subgradOn Ω φ x) :
      φ (x+t • d) = φ x+t*f d := by
    have a := hf _ ha
    have b := hf _ hb
    simp only [map_sub,map_add,map_smul,smul_eq_mul] at a b
    linarith
  exact (mul_left_cancel₀ ht.ne') (add_left_cancel ((lower p hp).symm.trans (lower q hq)))

theorem subgradOn_compact_at {Ω : Set E} (ho : IsOpen Ω) {φ : E → ℝ} (hf : ConvexOn ℝ Ω φ)
    {x : E} (hx : x ∈ Ω) : IsCompact (subgradOn Ω φ x) := by
  have g := compact_subgradOn_graph ho (isCompact_singleton (x := x)) (singleton_subset_iff.mpr hx) hf
  convert g.image continuous_snd using 1
  ext p
  constructor
  · intro hp
    exact ⟨(x,p),⟨rfl,hp⟩,rfl⟩
  · rintro ⟨⟨y,q⟩,⟨hy,hq⟩,rfl⟩
    obtain rfl : y=x := hy
    exact hq

/-- Fix a single normal covector to the common flat. The same orientation
can then be used for every kinked entry across that flat. -/
theorem kink_subgradient_segment {Ω : Set E} (ho : IsOpen Ω) {φ : E → ℝ} (hf : ConvexOn ℝ Ω φ)
    {x : E} (hx : x ∈ Ω) (N : E →L[ℝ] ℝ) (e : E) (unit : N e=1)
    (flat : ∀ d, N d=0 → d ∈ flatDirectionsOn Ω φ x)
    (kink : ¬ (subgradOn Ω φ x).Subsingleton) :
    ∃ p : E →L[ℝ] ℝ, ∃ h : ℝ, 0 < h ∧
      subgradOn Ω φ x = (fun t : ℝ => p+t • N) '' Icc 0 h := by
  let S := subgradOn Ω φ x
  have hc := subgradOn_compact_at ho hf hx
  have ne := subgradOn_nonempty ho hf hx
  let ev (p : E →L[ℝ] ℝ) := p e
  have cont : Continuous ev := by dsimp [ev]; fun_prop
  obtain ⟨p,hp,low⟩ := hc.exists_isMinOn ne cont.continuousOn
  obtain ⟨q,hq,high⟩ := hc.exists_isMaxOn ne cont.continuousOn
  have eq (f : E →L[ℝ] ℝ) (mem : f ∈ S) : f=p+(ev f-ev p) • N := by
    ext y
    have ker : N (y-N y • e)=0 := by simp [unit]
    have same := subgradients_agree_on_flat (flat _ ker) mem hp
    simp only [map_sub,map_smul,smul_eq_mul] at same
    change f y=p y+(f e-p e)*N y
    nlinarith only [same]
  have pos : 0 < ev q-ev p := by
    by_contra! hh
    apply kink
    intro a ha b hb
    have sa : ev a=ev p := le_antisymm ((high ha).trans (by linarith)) (low ha)
    have sb : ev b=ev p := le_antisymm ((high hb).trans (by linarith)) (low hb)
    exact (eq a ha).trans ((by rw [sa,sb] : p+(ev a-ev p) • N=p+(ev b-ev p) • N).trans (eq b hb).symm)
  refine ⟨p,ev q-ev p,pos,?_⟩
  ext f
  constructor
  · intro mem
    exact ⟨_,⟨sub_nonneg.mpr (low mem),sub_le_sub_right (high mem) _⟩,(eq f mem).symm⟩
  · rintro ⟨t,ht,rfl⟩
    have seg : t ∈ segment ℝ (0:ℝ) (ev q-ev p) := by rwa [segment_eq_Icc pos.le]
    obtain ⟨a,b,ha,hb,sum,value⟩ := seg
    change a*0+b*(ev q-ev p)=t at value
    simp only [mul_zero,zero_add] at value
    have h := convex_subgradOn Ω φ x hp hq ha hb sum
    convert h using 1
    calc
      p+t • N = (a+b) • p+(b*(ev q-ev p)) • N := by rw [value,sum,one_smul]
      _ = a • p+b • (p+(ev q-ev p) • N) := by module
      _ = _ := by rw [← eq q hq]

end AFEquality.Separator
