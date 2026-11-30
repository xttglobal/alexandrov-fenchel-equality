/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.LocalFlatDirections

/-! The affine directions of the sum of convex functions are the intersection
of their affine direction spaces, also on an open convexity domain. -/

noncomputable section
namespace AFEquality
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem mem_flatDirectionsOn_iff_eventually {Ω : Set E} (ho : IsOpen Ω) {φ : E → ℝ}
    (hf : ConvexOn ℝ Ω φ) {x : E} (hx : x ∈ Ω) (d : E) :
    d ∈ flatDirectionsOn Ω φ x ↔ ∀ᶠ t : ℝ in 𝓝 0, x+t • d ∈ Ω ∧ x-t • d ∈ Ω ∧
      φ (x+t • d)+φ (x-t • d) = 2*φ x := by
  obtain ⟨p,hp⟩ := subgradOn_nonempty ho hf hx
  constructor
  · intro h
    rw [flatDirectionsOn_eq_lineGerms hf hx hp] at h
    change ∀ᶠ t : ℝ in 𝓝 0, x+t • d ∈ Parabolic.contactSet Ω φ p at h
    have refl : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
    filter_upwards [h,refl h] with t ha hb
    have hb' : x-t • d ∈ Parabolic.contactSet Ω φ p := by
      change x+(-t) • d ∈ Parabolic.contactSet Ω φ p at hb
      simpa [sub_eq_add_neg] using hb
    have c : x ∈ Parabolic.contactSet Ω φ p := ⟨hx,hp⟩
    have ea := Parabolic.contact_intercept ha c
    have eb := Parabolic.contact_intercept hb' c
    simp only [map_add,map_sub,map_smul,smul_eq_mul] at ea eb
    exact ⟨ha.1,hb'.1,by linarith⟩
  · intro h
    obtain ⟨t,ht,e⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      (h.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨t,ht,e⟩

theorem flatDirectionsOn_sum {ι : Type*} {Ω : Set E} (ho : IsOpen Ω) (hc : Convex ℝ Ω)
    {x : E} (hx : x ∈ Ω) (F : ι → E → ℝ) (hf : ∀ j, ConvexOn ℝ Ω (F j))
    (I : Finset ι) (d : E) :
    d ∈ flatDirectionsOn Ω (∑ j ∈ I, F j) x ↔ ∀ j ∈ I, d ∈ flatDirectionsOn Ω (F j) x := by
  classical
  constructor
  · rintro ⟨t,ht,ha,hb,eq⟩ j hj
    let g (j : ι) := F j (x+t • d)+F j (x-t • d)-2*F j x
    have mid : (1/2 : ℝ) • (x+t • d)+(1/2 : ℝ) • (x-t • d) = x := by module
    have nn (i : ι) : 0 ≤ g i := by
      have e := (hf i).2 ha hb (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)
      rw [mid] at e
      change F i x ≤ 1/2 * F i (x+t • d) + 1/2 * F i (x-t • d) at e
      dsimp only [g]; linarith
    have sum : ∑ i ∈ I, g i = 0 := by
      simp only [g,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
      simp only [Finset.sum_apply] at eq
      linarith
    have zero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp sum j hj
    exact ⟨t,ht,ha,hb,sub_eq_zero.mp zero⟩
  · intro h
    have cv : ConvexOn ℝ Ω (∑ j ∈ I, F j) := by
      clear h
      induction I using Finset.induction_on with
      | empty => rw [Finset.sum_empty]; exact convexOn_const (0:ℝ) hc
      | insert j I hj ih => rw [Finset.sum_insert hj]; exact (hf j).add ih
    apply (mem_flatDirectionsOn_iff_eventually ho cv hx d).mpr
    have cplus : Continuous (fun t : ℝ => x+t • d) := by fun_prop
    have cminus : Continuous (fun t : ℝ => x-t • d) := by fun_prop
    have a : ∀ᶠ t : ℝ in 𝓝 0, x+t • d ∈ Ω := (cplus.tendsto 0) (by simpa using ho.mem_nhds hx)
    have b : ∀ᶠ t : ℝ in 𝓝 0, x-t • d ∈ Ω := (cminus.tendsto 0) (by simpa using ho.mem_nhds hx)
    have all (j) (hj : j ∈ I) := (mem_flatDirectionsOn_iff_eventually ho (hf j) hx d).mp (h j hj)
    filter_upwards [(eventually_all_finset I).mpr all,a,b] with t h₁ h₂ h₃
    refine ⟨h₂,h₃,?_⟩
    simp only [Finset.sum_apply,← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => (h₁ j hj).2.2

end AFEquality
