/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NullExtremeInteriorChordPatch
import AFEquality.GapLengthRawPhysicalFrame
import Mathlib.GroupTheory.CosetCover

/-! Select one system of height coordinates transverse to all three
original chord fields. The distinguished entry differs from both partners. -/

noncomputable section
namespace AFEquality.NullExtremeInterior
open Set Metric Module Filter Parabolic RuledQuadric
open scoped Topology RealInnerProductSpace

private theorem common_vertical (u : Fin 3 → Sphere 3) :
    ∃ A : Space 3 ≃ₗᵢ[ℝ] Space 3, ∀ j, ⟪A (EuclideanSpace.single 2 1),(u j).val⟫ ≠ 0 := by
  let P (j : Fin 3) := (ℝ ∙ (u j).val)ᗮ
  have nontop (j : Fin 3) : P j ≠ ⊤ := by
    have nz : (u j).val ≠ 0 := fun h => by simpa [h] using mem_sphere_zero_iff_norm.mp (u j).property
    exact fun h => nz (Submodule.span_singleton_eq_bot.mp ((Submodule.orthogonal_eq_top_iff _).mp h))
  have existsNormal : ∃ v : Space 3, ∀ j, v ∉ P j := by
    by_contra! h
    have cover : ⋃ j, (P j : Set (Space 3)) = univ := Set.eq_univ_of_forall fun v => mem_iUnion.mpr (h v)
    obtain ⟨j,top⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ cover
    exact nontop j top
  obtain ⟨v,hv⟩ := existsNormal
  have nz : v≠0 := fun eq => hv 0 (eq ▸ (P 0).zero_mem)
  let n := ‖v‖⁻¹ • v
  have unit : ‖n‖=1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)]
  let e : Space 3 := EuclideanSpace.single 2 1
  let A := Submodule.reflection (ℝ ∙ (e-n))ᗮ
  have axis : A e=n := by apply Submodule.reflection_sub; simp [e,EuclideanSpace.norm_single,unit]
  refine ⟨A,fun j => ?_⟩
  change ⟪A e,(u j).val⟫ ≠ 0
  rw [axis,real_inner_smul_left]
  exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr nz))
    (fun eq => hv j (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr eq))

theorem frame_transverse_to_all {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3} (hx : x∈ball a R)
    (ext : extremeOn Ω F x) :
    ∃ A : Space 3 ≃ₗᵢ[ℝ] Space 3, ∀ j (v : Sphere 3),
      v.val ∈ gapFlatSpace ((gapPageFrame x A) ⁻¹' Ω) (F j ∘ gapPageFrame x A) 0 → v.val 2≠0 := by
  let T (j) := gapFlatSpace Ω (F j) x
  let u (j) := gapUnit (T j)
  obtain ⟨A,hA⟩ := common_vertical u
  refine ⟨A,?_⟩
  intro j v hv
  have rank : finrank ℝ (T j)=1 := (S.flat_chord hx ext j).1
  have mem : (u j).val∈T j := gapUnit_mem rank
  have nz : (u j).val≠0 := fun h => by simpa [h] using mem_sphere_zero_iff_norm.mp (u j).property
  have span : ℝ ∙ (u j).val=T j := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr mem)
    (by rw [rank,finrank_span_singleton nz])
  have av := (gapFlatSpace_frame_iff x A 0 v.val).mp hv
  have aT : A v.val∈T j := by simpa using av
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp (span.symm ▸ aT)
  have vp : v.val≠0 := fun eq => by simpa [eq] using mem_sphere_zero_iff_norm.mp v.property
  have tn : t≠0 := by rintro rfl; exact vp (A.injective (by simpa using ht.symm))
  let e : Space 3 := EuclideanSpace.single 2 1
  have inn : ⟪A e,A v.val⟫ = v.val 2 := by rw [A.inner_map_map]; simp [e,EuclideanSpace.inner_single_left]
  rw [← inn,← ht,real_inner_smul_right]
  exact mul_ne_zero tn (hA j)

/-- Some flat line of the triple differs from each of the other two. -/
theorem distinguish_entry {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3} (hx : x∈ball a R)
    (ext : extremeOn Ω F x) : ∃ σ : Equiv.Perm (Fin 3),
      gapFlatSpace Ω (F (σ 0)) x ≠ gapFlatSpace Ω (F (σ 1)) x ∧
      gapFlatSpace Ω (F (σ 0)) x ≠ gapFlatSpace Ω (F (σ 2)) x := by
  let T (j) := gapFlatSpace Ω (F j) x
  have cp := isCompact_closedBall a R |>.of_isClosed_subset isClosed_closure (closure_minimal ball_subset_closedBall isClosed_closedBall)
  have lines := flat_lines_of_null_extreme S.open_domain isOpen_ball cp
    ((closure_minimal ball_subset_closedBall isClosed_closedBall).trans S.contains) F S.convex hx ext S.nullity
  have notAll (h1 : T 0=T 1) (h2 : T 0=T 2) : False := by
    let v := gapUnit (T 0)
    have mem : v.val∈T 0 := gapUnit_mem (lines.1 0)
    have eq := lines.2 v.val fun j => by
      rw [← gapFlatSpace_coe S.open_domain (S.convex j) (S.contains (ball_subset_closedBall hx))]
      change v.val∈T j
      fin_cases j
      · exact mem
      · exact h1 ▸ mem
      · exact h2 ▸ mem
    simpa [eq] using mem_sphere_zero_iff_norm.mp v.property
  by_cases h1 : T 0=T 1
  · have h2 : T 0≠T 2 := notAll h1
    refine ⟨Equiv.swap 0 2, ?_, ?_⟩
    · change T ((Equiv.swap 0 2) 0) ≠ T ((Equiv.swap 0 2) 1)
      rw [show (Equiv.swap (0 : Fin 3) 2) 0=2 by decide,show (Equiv.swap (0 : Fin 3) 2) 1=1 by decide,← h1]
      exact Ne.symm h2
    · change T ((Equiv.swap 0 2) 0) ≠ T ((Equiv.swap 0 2) 2)
      simpa using Ne.symm h2
  by_cases h2 : T 0=T 2
  · refine ⟨Equiv.swap 0 1, ?_, ?_⟩
    · change T ((Equiv.swap 0 1) 0) ≠ T ((Equiv.swap 0 1) 1)
      simpa using Ne.symm h1
    · change T ((Equiv.swap 0 1) 0) ≠ T ((Equiv.swap 0 1) 2)
      rw [show (Equiv.swap (0 : Fin 3) 1) 0=1 by decide,show (Equiv.swap (0 : Fin 3) 1) 2=2 by decide,← h2]
      exact Ne.symm h1
  exact ⟨Equiv.refl _,h1,h2⟩

end AFEquality.NullExtremeInterior
