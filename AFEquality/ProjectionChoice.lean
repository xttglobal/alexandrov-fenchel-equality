/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.TouchingProjection
import Mathlib.Algebra.Module.Submodule.Union

/-! Choosing one hyperplane that preserves all the dimension bounds of the
extreme-direction condition. -/

noncomputable section

namespace AFEquality

open Set
open scoped RealInnerProductSpace

/-- A common hyperplane through the exposing direction cuts the span of each touching cone
to dimension at most the hyperplane dimension minus the size of its subfamily. -/
theorem exists_extreme_hyperplane {n : ℕ} (C : Fin n → Body (n+2)) (u : Sphere (n+2))
    (hu : u ∈ extremeDirections C) : ∃ v : Sphere (n+2), ⟪u.val,v.val⟫ = 0 ∧
      ∀ I : Finset (Fin n), I.Nonempty →
        Module.finrank ℝ (Submodule.span ℝ (touchingCone (∑ i ∈ I, C i) u.val) ⊓
          (ℝ ∙ v.val)ᗮ : Submodule ℝ (Space (n+2))) + I.card ≤ n+1 := by
  classical
  let U := (ℝ ∙ u.val)ᗮ
  let T (I : Finset (Fin n)) := Submodule.span ℝ (touchingCone (∑ i ∈ I, C i) u.val)
  have hu0 : u.val ≠ 0 := fun h => by simpa [h] using mem_sphere_zero_iff_norm.mp u.property
  have dimU : Module.finrank ℝ U = n+1 := by
    have h := (ℝ ∙ u.val).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hu0,finrank_euclideanSpace,Fintype.card_fin] at h
    dsimp only [U]
    omega
  letI : Nontrivial U := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let P (I : Finset (Fin n)) : Submodule ℝ U :=
    if Module.finrank ℝ (T I)ᗮ ≤ n then ((T I)ᗮ).comap U.subtype else ⊥
  have proper (I : Finset (Fin n)) : P I ≠ ⊤ := by
    dsimp only [P]
    split_ifs with h
    · intro htop
      have hle : U ≤ (T I)ᗮ := by
        intro x hx
        change (⟨x,hx⟩ : U) ∈ ((T I)ᗮ).comap U.subtype
        rw [htop]
        trivial
      have := Submodule.finrank_mono hle
      omega
    · exact bot_ne_top
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P proper
  have hx0 : (x : Space (n+2)) ≠ 0 := by
    intro he
    have hxe : x = 0 := Subtype.ext he
    exact hx ∅ (by rw [hxe]; exact (P ∅).zero_mem)
  let v := ‖x.val‖⁻¹ • x.val
  have hnorm : 0 < ‖x.val‖ := norm_pos_iff.mpr hx0
  have hv : ‖v‖ = 1 := by simp [v,norm_smul,hnorm.ne']
  refine ⟨⟨v,mem_sphere_zero_iff_norm.mpr hv⟩,?_,?_⟩
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (U.smul_mem _ x.property)
  · intro I hI
    change Module.finrank ℝ (T I ⊓ (ℝ ∙ v)ᗮ : Submodule ℝ (Space (n+2))) + I.card ≤ n+1
    have dim := (T I).finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace,Fintype.card_fin] at dim
    have he : I.card ≤ Module.finrank ℝ (T I)ᗮ := hu I hI
    have hle : T I ⊓ (ℝ ∙ v)ᗮ ≤ T I := inf_le_left
    by_cases eqdim : I.card = Module.finrank ℝ (T I)ᗮ
    · have hcard : Module.finrank ℝ (T I)ᗮ ≤ n := by simpa [← eqdim] using I.card_le_univ
      have hnot : x.val ∉ (T I)ᗮ := by simpa [P,hcard] using hx I
      have hvnot : v ∉ (T I)ᗮ := by
        intro h
        exact hnot ((((T I)ᗮ).smul_mem_iff (inv_ne_zero hnorm.ne')).mp h)
      have hlt : T I ⊓ (ℝ ∙ v)ᗮ < T I := lt_of_le_of_ne hle (by
        intro eq
        apply hvnot
        intro y hy
        have hboth : y ∈ T I ⊓ (ℝ ∙ v)ᗮ := eq.symm ▸ hy
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp hboth.2)
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
    · have := Submodule.finrank_mono hle
      omega

end AFEquality
