/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NormalFormUniformChords
import AFEquality.RuledQuadricFlatTransport

/-! The local fixed-pair conclusion in the original function chart after the
pointwise exclusion of three distinct lines. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Set Metric Module Extrusion

theorem fixed_pair_on_null_ball (σ : Equiv.Perm (Fin 3)) {Ω : Set (Space 3)} (ho : IsOpen Ω)
    (a : Space 3) {R : ℝ} (hR : 0<R) (inc : closedBall a R ⊆ Ω)
    (F : Fin 3 → Space 3 → ℝ) (hf : ∀ j, ConvexOn ℝ Ω (F j))
    (zero : mixedMongeAmpereMass Ω (ball a R) F=0) (ext : extremeOn Ω F a) :
    let T (j : Fin 3) (x : Space 3) := Submodule.span ℝ (flatDirectionsOn Ω (F (σ j)) x)
    (∀ x ∈ ball a (R/2), extremeOn Ω F x → T 0 x=T 1 x ∨ T 0 x=T 2 x ∨ T 1 x=T 2 x) →
    T 0 a ≠ T 1 a → T 0 a ≠ T 2 a →
    ∃ ε : ℝ, 0<ε ∧ ε≤R/4 ∧ ∀ x ∈ ball a ε, extremeOn Ω F x →
      T 1 x=T 2 x ∧ T 0 x ≠ T 1 x := by
  intro T pointwise first second
  let i : Fin 4 := 0
  let D := ball a R
  have ao : a ∈ D := mem_ball_self hR
  have sub : D ⊆ Ω := ball_subset_closedBall.trans inc
  choose C _ rep using fun j => exists_body_chart_eqOn i ho (isCompact_closedBall a R)
    inc (hf j) ⟨a,mem_closedBall_self hR.le⟩
  let G (j : Fin 3) := chartFunction i (C j)
  let S (j : Fin 3) (x : Space 3) := Submodule.span ℝ (symmetricFlatDirections (G (σ j)) x)
  have hg j : ConvexOn ℝ univ (G j) := convexOn_chartFunction i _
  have flat (j) (x) (hx : x ∈ D) : flatDirectionsOn univ (G j) x=flatDirectionsOn Ω (F j) x :=
    local_flat_eq_of_agree isOpen_univ ho isOpen_ball (subset_univ _) sub hx (hg j) (hf j)
      ((rep j).mono ball_subset_closedBall)
  have spaces (j x) (hx : x ∈ D) : S j x = T j x := by
    change Submodule.span ℝ (symmetricFlatDirections (G (σ j)) x)=_
    rw [← flatDirectionsOn_univ,flat (σ j) x hx]
  have extremes (x) (hx : x ∈ D) : x ∈ functionExtremePoints G ↔ extremeOn Ω F x := by
    have same (I : Finset (Fin 3)) : symmetricFlatDirections (∑ j ∈ I,G j) x =
        flatDirectionsOn Ω (∑ j ∈ I,F j) x := by
      rw [← flatDirectionsOn_univ]
      ext d
      rw [flatDirectionsOn_sum isOpen_univ convex_univ (mem_univ x) G hg,
        flatDirectionsOn_sum ho (hf 0).1 (sub hx) F hf]
      simp only [flat _ x hx]
    exact ⟨fun h I hi => same I ▸ h I hi,fun h I hi => (same I).symm ▸ h I hi⟩
  have m := mixedMass_eq_of_agree_near isOpen_univ ho isOpen_ball (subset_univ _) sub
    (Subset.rfl : D ⊆ D) G F hg hf convex_univ (hf 0).1 (fun j => (rep j).mono ball_subset_closedBall)
  have half : ball a (R/2) ⊆ D := ball_subset_ball (by linarith)
  have pair : ∀ x ∈ functionExtremePoints G ∩ ball a (R/2), S 0 x=S 1 x ∨ S 0 x=S 2 x ∨ S 1 x=S 2 x := by
    rintro x ⟨h,hx⟩
    simpa only [spaces _ _ (half hx)] using pointwise x hx ((extremes x (half hx)).mp h)
  obtain ⟨ε,hε,small,stable⟩ := fixed_pair_on_null_chart σ i C a hR (m.trans zero) ((extremes a ao).mpr ext)
    pair (show S 0 a ≠ S 1 a by simpa only [spaces _ _ ao] using first)
      (show S 0 a ≠ S 2 a by simpa only [spaces _ _ ao] using second)
  refine ⟨ε,hε,small,?_⟩
  intro x hx he
  have inside : x ∈ D := ball_subset_ball (small.trans (by linarith)) hx
  exact (show S 1 x=S 2 x ∧ S 0 x ≠ S 1 x from stable x ⟨(extremes x inside).mpr he,hx⟩)
    |> fun h => by simpa only [spaces _ _ inside] using h

private theorem three_values {X : Type*} (v : Fin 3 → X) (σ : Equiv.Perm (Fin 3))
    (duplicate : ∃ i j, i ≠ j ∧ v i=v j) :
    v (σ 0)=v (σ 1) ∨ v (σ 0)=v (σ 2) ∨ v (σ 1)=v (σ 2) := by
  obtain ⟨i,j,ij,eq⟩ := duplicate
  obtain ⟨i,rfl⟩ := σ.surjective i
  obtain ⟨j,rfl⟩ := σ.surjective j
  fin_cases i <;> fin_cases j <;> first | exact (ij rfl).elim | tauto

private theorem exists_odd_index {X : Type*} (v : Fin 3 → X)
    (notall : ¬ (v 0=v 1 ∧ v 0=v 2)) :
    ∃ σ : Equiv.Perm (Fin 3), v (σ 0) ≠ v (σ 1) ∧ v (σ 0) ≠ v (σ 2) := by
  by_cases h : v 0=v 1
  · have n : v 0 ≠ v 2 := fun h' => notall ⟨h,h'⟩
    refine ⟨Equiv.swap 0 2,?_,?_⟩
    · change v 2 ≠ v 1
      exact fun e => n (h.trans e.symm)
    · exact n.symm
  · by_cases e : v 0=v 2
    · refine ⟨Equiv.swap 0 1,Ne.symm h,?_⟩
      change v 1 ≠ v 2
      exact fun h' => h (e.trans h'.symm)
    · exact ⟨Equiv.refl _,h,e⟩

/-- Once pairwise distinct flat directions are excluded pointwise, the null
and extreme hypotheses determine an odd entry and a single coincident pair
on a whole relative neighborhood. -/
theorem fixed_pair_of_exclusion {Ω : Set (Space 3)} (ho : IsOpen Ω)
    (a : Space 3) {R : ℝ} (hR : 0<R) (inc : closedBall a R ⊆ Ω)
    (F : Fin 3 → Space 3 → ℝ) (hf : ∀ j, ConvexOn ℝ Ω (F j))
    (zero : mixedMongeAmpereMass Ω (ball a R) F=0) (ext : extremeOn Ω F a) :
    let T (j : Fin 3) (x : Space 3) := Submodule.span ℝ (flatDirectionsOn Ω (F j) x)
    (∀ x ∈ ball a (R/2), extremeOn Ω F x → ∃ i j : Fin 3, i ≠ j ∧ T i x=T j x) →
    ∃ (σ : Equiv.Perm (Fin 3)) (ε : ℝ), 0<ε ∧ ε≤R/4 ∧ ∀ x ∈ ball a ε, extremeOn Ω F x →
      T (σ 1) x=T (σ 2) x ∧ T (σ 0) x ≠ T (σ 1) x := by
  intro T duplicate
  have ao : a ∈ Ω := inc (mem_closedBall_self hR.le)
  have rank := flat_lines_of_null_extreme ho isOpen_ball (isCompact_closedBall a R |>.of_isClosed_subset
    isClosed_closure (closure_minimal ball_subset_closedBall isClosed_closedBall))
    ((closure_minimal ball_subset_closedBall isClosed_closedBall).trans inc)
    F hf (mem_ball_self hR) ext zero
  have notall : ¬ (T 0 a=T 1 a ∧ T 0 a=T 2 a) := by
    rintro ⟨h₁,h₂⟩
    obtain ⟨d,mem,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show T 0 a ≠ ⊥ by
      intro h
      have zeroDim := Submodule.finrank_eq_zero.mpr h
      exact Nat.zero_ne_one (zeroDim.symm.trans (rank.1 0)))
    apply nz (rank.2 d ?_)
    intro j
    have hj : d ∈ T j a := by fin_cases j; exact mem; exact h₁ ▸ mem; exact h₂ ▸ mem
    obtain ⟨p,hp⟩ := subgradOn_nonempty ho (hf j) ao
    change d ∈ Submodule.span ℝ (flatDirectionsOn Ω (F j) a) at hj
    rw [flatDirectionsOn_eq_lineGerms (hf j) ao hp,Submodule.span_eq] at hj
    exact (flatDirectionsOn_eq_lineGerms (hf j) ao hp).symm ▸ hj
  obtain ⟨σ,h₁,h₂⟩ := exists_odd_index (fun j => T j a) notall
  exact ⟨σ,fixed_pair_on_null_ball σ ho a hR inc F hf zero ext
    (fun x hx ex => three_values (fun j => T j x) σ (duplicate x hx ex)) h₁ h₂⟩

end AFEquality.RuledQuadric

