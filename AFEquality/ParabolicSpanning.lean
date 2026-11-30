/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.EnvelopeContacts
import AFEquality.ParabolicCrossing

/-! Limiting contact simplices and spanning segments in the envelope crossing theorem. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter
open scoped Topology

/-- Splitting a limiting simplex at its two positively weighted endpoints yields a
segment containing the original barycenter at every sufficiently late stage.
Vertices of limiting weight zero can all be included in either part. -/
theorem spanning_segments_of_two_limit_points {k : ℕ} {w : ℕ → Fin k → ℝ}
    {v : ℕ → Fin k → Space 3} {w₀ : Fin k → ℝ} {v₀ : Fin k → Space 3}
    (hw : ∀ j, Tendsto (fun t => w t j) atTop (𝓝 (w₀ j)))
    (hv : ∀ j, Tendsto (fun t => v t j) atTop (𝓝 (v₀ j)))
    (hn : ∀ t j, 0 ≤ w t j) (hs : ∀ t, ∑ j, w t j = 1)
    {a b x : Space 3} (ha : a ≠ x) (hb : b ≠ x)
    (bar : ∑ j, w₀ j • v₀ j = x) (ends : ∀ j, 0 < w₀ j → v₀ j = a ∨ v₀ j = b)
    {Z : ℕ → Set (Space 3)} (cv : ∀ t, Convex ℝ (Z t)) (inZ : ∀ t j, v t j ∈ Z t) :
    ∃ A B : ℕ → Space 3, Tendsto A atTop (𝓝 a) ∧ Tendsto B atTop (𝓝 b) ∧
      ∀ᶠ t in atTop, A t ∈ Z t ∧ B t ∈ Z t ∧ (∑ j, w t j • v t j) ∈ segment ℝ (A t) (B t) := by
  classical
  let S := Finset.univ.filter (fun j => v₀ j = b)
  let m (J : Finset (Fin k)) := ∑ j ∈ J, w₀ j
  let M (J : Finset (Fin k)) (t : ℕ) := ∑ j ∈ J, w t j
  have hm (J : Finset (Fin k)) : Tendsto (M J) atTop (𝓝 (m J)) :=
    tendsto_finsetSum J fun j _ => hw j
  have hn₀ (j) : 0 ≤ w₀ j := ge_of_tendsto (hw j) (Eventually.of_forall fun t => hn t j)
  have mass : m Sᶜ + m S = 1 := by
    have eq := tendsto_nhds_unique (hm Finset.univ) (show Tendsto (M Finset.univ) atTop (𝓝 1) by
      simpa only [M,hs] using (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))))
    exact (Finset.sum_compl_add_sum S w₀).trans eq
  have part (J : Finset (Fin k)) (c : Space 3) (hc : ∀ j ∈ J, w₀ j ≠ 0 → v₀ j = c) :
      ∑ j ∈ J, w₀ j • v₀ j = m J • c := by
    rw [show m J • c = ∑ j ∈ J, w₀ j • c from Finset.sum_smul ..]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases e : w₀ j = 0
    · simp [e]
    · rw [hc j hj e]
  have neg := part Sᶜ a fun j hj hn' =>
    (ends j (lt_of_le_of_ne (hn₀ j) hn'.symm)).resolve_right
      (fun eq => Finset.mem_compl.mp hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩))
  have pos := part S b fun j hj _ => (Finset.mem_filter.mp hj).2
  have bary := (Finset.sum_compl_add_sum S (fun j => w₀ j • v₀ j)).trans bar
  rw [neg,pos] at bary
  have nn (J : Finset (Fin k)) : 0 ≤ m J := Finset.sum_nonneg fun j _ => hn₀ j
  have ma : 0 < m Sᶜ := (nn _).lt_of_ne (by
    intro e
    rw [← e,zero_add] at mass
    exact hb (by simpa [← e,mass] using bary))
  have mb : 0 < m S := (nn _).lt_of_ne (by
    intro e
    rw [← e,add_zero] at mass
    exact ha (by simpa [← e,mass] using bary))
  let P (J : Finset (Fin k)) (t : ℕ) := J.centerMass (w t) (v t)
  have lim (J : Finset (Fin k)) {c : Space 3} (hc : ∑ j ∈ J, w₀ j • v₀ j = m J • c)
      (hp : 0 < m J) : Tendsto (P J) atTop (𝓝 c) := by
    have vec := tendsto_finsetSum J fun j _ => (hw j).smul (hv j)
    have h := ((hm J).inv₀ hp.ne').smul vec
    simpa only [P,Finset.centerMass,M,hc,← mul_smul,inv_mul_cancel₀ hp.ne',one_smul] using h
  refine ⟨P Sᶜ,P S,lim _ neg ma,lim _ pos mb,?_⟩
  filter_upwards [(hm Sᶜ).eventually_const_lt ma,(hm S).eventually_const_lt mb] with t ht₁ ht₂
  have total : M Sᶜ t + M S t = 1 := (Finset.sum_compl_add_sum S (w t)).trans (hs t)
  refine ⟨(cv t).centerMass_mem (fun j _ => hn t j) ht₁ (fun j _ => inZ t j),
    (cv t).centerMass_mem (fun j _ => hn t j) ht₂ (fun j _ => inZ t j),?_⟩
  refine ⟨M Sᶜ t,M S t,ht₁.le,ht₂.le,total,?_⟩
  simp only [P,Finset.centerMass,← mul_smul,show (∑ j ∈ Sᶜ, w t j) = M Sᶜ t from rfl,
    show (∑ j ∈ S, w t j) = M S t from rfl,mul_inv_cancel₀ ht₁.ne',mul_inv_cancel₀ ht₂.ne',one_smul]
  exact Finset.sum_compl_add_sum S _

end AFEquality.Parabolic
