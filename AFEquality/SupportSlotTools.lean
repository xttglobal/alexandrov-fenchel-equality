/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.EnvelopeBodyReplacement
import AFEquality.SummedFlats
import AFEquality.CapSupportLift

/-! Slot deletion, replacement, and addition for the lower support argument
with repeated references. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory Module Extrusion

/-- An orthogonal change of coordinates takes an arbitrary spherical normal
to the origin of a prescribed chart. -/
theorem schneider_of_center_support {m : ℕ} (C : Fin (m+1) → Body (m+2))
    (lower : ∀ (R : Space (m+2) ≃ₗᵢ[ℝ] Space (m+2)) (i : Fin (m+2)),
      let D := Orthogonal.body R ∘ C
      0 ∈ functionExtremePoints (fun j => chartFunction i (D j)) →
        gnomonic i 0 ∈ (mixedAreaMeasure D : Measure _).support) : SchneiderFor C := by
  let μ := mixedAreaMeasure C
  have upper := upper_support_bodies C
  refine ⟨μ,mixedAreaMeasure_represents _,(upper.1.trans upper.2).antisymm ?_⟩
  apply closure_minimal _ Measure.isClosed_support
  intro u hu
  let i : Fin (m+2) := 0
  let w := gnomonic i 0
  let R := Submodule.reflection (ℝ ∙ (u.val-w.val))ᗮ
  have eq : Orthogonal.sphere R u = w := by
    apply Subtype.ext
    apply Submodule.reflection_sub
    rw [mem_sphere_zero_iff_norm.mp u.property,mem_sphere_zero_iff_norm.mp w.property]
  let D := Orthogonal.body R ∘ C
  have e : w ∈ extremeDirections D := eq ▸ extreme_orthogonal R C u hu
  have mem := lower R i ((gnomonic_extreme_iff i D 0).mp e)
  have trans := (mixedAreaMeasure_represents D).unique (Orthogonal.area_body R (mixedAreaMeasure_represents C))
  apply (Orthogonal.mem_support_map R _ u).mp
  rwa [eq,← trans]

theorem area_cons_add {m : ℕ} (C : Fin m → Body (m+2)) (P Q : Body (m+2)) :
    (mixedAreaMeasure (Fin.cons (P+Q) C)).toMeasure =
      (mixedAreaMeasure (Fin.cons P C)).toMeasure + (mixedAreaMeasure (Fin.cons Q C)).toMeasure := by
  let μ (D : Fin (m+1) → Body (m+2)) := (mixedAreaMeasure D).toMeasure
  have update (T : Body (m+2)) : Function.update (Fin.cons P C : Fin (m+1) → Body (m+2)) 0 T = Fin.cons T C := by
    funext j
    refine Fin.cases (by simp) (fun k => ?_) j
    simp [Fin.succ_ne_zero]
  have e := mixedArea_update_summand μ mixedAreaMeasure_represents (Fin.cons P C) 0 1 Q
  simpa only [Fin.cons_zero,one_smul,update] using e

theorem area_cons_swap {m : ℕ} (D : Fin m → Body (m+3)) (K L : Body (m+3)) :
    (mixedAreaMeasure (Fin.cons K (Fin.cons L D))).toMeasure =
      (mixedAreaMeasure (Fin.cons L (Fin.cons K D))).toMeasure := by
  apply (mixedAreaMeasure_represents _).unique
  refine ⟨(mixedAreaMeasure_represents _).1,fun T => ?_⟩
  rw [(mixedAreaMeasure_represents _).2]
  unfold mixedVolume
  simp only [List.ofFn_cons]
  rw [volumeDifferences_perm ((List.Perm.swap _ _ (List.ofFn D)).cons T)]

theorem extreme_is_subtuple {n m k : ℕ} (C : Fin m → Body n) (e : Fin k ↪ Fin m) :
    extremeDirections C ⊆ extremeDirections (C ∘ e) := by
  intro u hu I ne
  have h := hu (I.map e) ne.map
  change (I.map e).card ≤ finrank ℝ (Submodule.span ℝ (touchingCone (∑ j ∈ I.map e, C j) u.val))ᗮ at h
  rw [Finset.sum_map,Finset.card_map] at h
  exact h

theorem mem_ball_support_of_tail {m : ℕ} (C : Fin m → Body (m+2)) (u : Sphere (m+2))
    (ext : u ∈ extremeDirections C) (support : SchneiderFor (Fin.cons (ballBody _) C)) :
    u ∈ (mixedAreaMeasure (Fin.cons (ballBody _) C) : Measure _).support := by
  obtain ⟨μ,repr,eq⟩ := support
  rw [(mixedAreaMeasure_represents _).unique repr,eq,extremeDirections_cons_ball C (le_refl _)]
  exact subset_closure ext

theorem flat_sum_univ_iff {n k : ℕ} (F : Fin k → Space n → ℝ) (hf : ∀ j, ConvexOn ℝ univ (F j))
    (I : Finset (Fin k)) (x d : Space n) :
    d ∈ symmetricFlatDirections (∑ j ∈ I, F j) x ↔ ∀ j ∈ I, d ∈ symmetricFlatDirections (F j) x := by
  simpa only [flatDirectionsOn_univ] using flatDirectionsOn_sum isOpen_univ convex_univ (mem_univ x) F hf I d

theorem functionExtremePoints_of_fewer_flats {n k : ℕ} (F G : Fin k → Space n → ℝ)
    (hf : ∀ j, ConvexOn ℝ univ (F j)) (hg : ∀ j, ConvexOn ℝ univ (G j)) {x : Space n}
    (inc : ∀ j, symmetricFlatDirections (G j) x ⊆ symmetricFlatDirections (F j) x) :
    x ∈ functionExtremePoints F → x ∈ functionExtremePoints G := by
  intro ext I hi
  have sub : symmetricFlatDirections (∑ j ∈ I, G j) x ⊆ symmetricFlatDirections (∑ j ∈ I, F j) x := by
    intro d hd
    exact (flat_sum_univ_iff F hf I x d).mpr (fun j hj => inc j ((flat_sum_univ_iff G hg I x d).mp hd j hj))
  exact (Nat.add_le_add_right (Submodule.finrank_mono (Submodule.span_mono sub)) _).trans (ext I hi)

theorem no_common_flat_at_extreme {n : ℕ} (F : Fin n → Space n → ℝ)
    (hf : ∀ j, ConvexOn ℝ univ (F j)) {x : Space n} [NeZero n] (ext : x ∈ functionExtremePoints F)
    {d : Space n} (flat : ∀ j, d ∈ symmetricFlatDirections (F j) x) : d=0 := by
  let A := Submodule.span ℝ (symmetricFlatDirections (∑ j, F j) x)
  have h := ext Finset.univ Finset.univ_nonempty
  rw [Finset.card_univ,Fintype.card_fin] at h
  have bot : A = ⊥ := Submodule.finrank_eq_zero.mp (show finrank ℝ A=0 by dsimp [A]; omega)
  have mem : d ∈ A := Submodule.subset_span ((flat_sum_univ_iff F hf Finset.univ x d).mpr (fun j _ => flat j))
  exact (Submodule.mem_bot ℝ).mp (bot ▸ mem)

theorem flat_add_chart {n : ℕ} (i : Fin (n+1)) (K L : Body (n+1)) (x d : Space n) :
    d ∈ symmetricFlatDirections (chartFunction i (K+L)) x ↔
      d ∈ symmetricFlatDirections (chartFunction i K) x ∧ d ∈ symmetricFlatDirections (chartFunction i L) x := by
  let F : Fin 2 → Space n → ℝ := ![chartFunction i K,chartFunction i L]
  have eq : (∑ j, F j)=chartFunction i (K+L) := by rw [Fin.sum_univ_two]; exact funext fun _ => (h_add ..).symm
  have cv (j : Fin 2) : ConvexOn ℝ univ (F j) := by
    fin_cases j <;> exact convexOn_chartFunction i _
  simpa only [eq,Finset.mem_univ,true_implies,Fin.forall_fin_two,F,Matrix.cons_val_zero,Matrix.cons_val_one] using
    flat_sum_univ_iff F cv Finset.univ x d

end AFEquality
