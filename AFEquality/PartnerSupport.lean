/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SettingLines
import AFEquality.FullFlatCell
import AFEquality.PointSlot

/-! Comparison support and partner-flat ranks along the null flat chords. -/

noncomputable section
namespace AFEquality.Extrusion
open Set Metric MeasureTheory Module Parabolic

/-- No reference is locally affine at a point of the mixed support. -/
theorem flat_rank_lt_at_mixed_support {m : ℕ} (i : Fin (m+2)) (B : Fin (m+1) → Body (m+2))
    {x : Space (m+1)} (mem : gnomonic i x ∈ (mixedAreaMeasure B).toMeasure.support) (j : Fin (m+1)) :
    finrank ℝ (Submodule.span ℝ (symmetricFlatDirections (chartFunction i (B j)) x)) < m+1 := by
  classical
  let f := chartFunction i (B j)
  obtain ⟨p,hp⟩ := subgradOn_nonempty isOpen_univ (convexOn_chartFunction i (B j)) (mem_univ x)
  let C := contactSet univ f p
  have xc : x ∈ C := ⟨trivial,hp⟩
  have cv : Convex ℝ C := convex_contactSet (convexOn_chartFunction i _) p
  let T := lineGerms C cv x xc
  have eq : symmetricFlatDirections f x = (T : Set _) := by
    rw [← flatDirectionsOn_univ,flatDirectionsOn_eq_lineGerms (convexOn_chartFunction i _) (mem_univ x) hp]
  change finrank ℝ (Submodule.span ℝ (symmetricFlatDirections f x)) < m+1
  rw [eq,Submodule.span_eq]
  by_contra! high
  have dim : finrank ℝ (Space (m+1))=m+1 := by simp
  have top : T=⊤ := Submodule.eq_top_of_finrank_eq (T.finrank_le.antisymm (dim.le.trans high))
  have inside := (lineGerms_eq_top_iff cv xc).mp top
  obtain ⟨a,ev⟩ := exists_chart_affine_point i p (f x-p x)
  let D := Function.update B j (pointBody a)
  have agree (k : Fin (m+1)) : EqOn (chartFunction i (B k)) (chartFunction i (D k)) (interior C) := by
    by_cases jk : k=j
    · subst k
      intro y hy
      have atY : y ∈ C := interior_subset hy
      have e := contact_intercept atY xc
      have val : f y=p y+(f x-p x) := by linarith
      change f y=h (D j) (chartVector i y)
      rw [show D j=pointBody a from Function.update_self ..,h_point,ev,val]
    · intro y _
      simp [D,Function.update_of_ne jk]
  have mass := mixedMass_eq_of_agree_near isOpen_univ isOpen_univ isOpen_interior (subset_univ _) (subset_univ _)
    (Subset.rfl : interior C ⊆ interior C) _ _ (fun k => convexOn_chartFunction i (B k))
    (fun k => convexOn_chartFunction i (D k)) convex_univ convex_univ agree
  have z : (mixedAreaMeasure D).toMeasure=0 :=
    (mixedAreaMeasure_represents _).unique (mixedAreaMeasure_zero_of_point j a (Function.update_self ..))
  have nz := (Measure.mem_support_iff_forall _).mp mem _ (((isOpenMap_gnomonic i) _ isOpen_interior).mem_nhds
    (mem_image_of_mem _ inside))
  apply nz.ne'
  apply (mixed_chart_null_iff i B isOpen_interior).mp
  rw [mass,mixed_chart_null_iff i D isOpen_interior,z,Measure.coe_zero,Pi.zero_apply]

/-- One flat of dimension at most one and a partner of dimension at most
two suffice to put the pair in the ball-reference support in dimension four. -/
theorem pair_comparison_support (i : Fin 4) (B : Fin 2 → Body 4) (x : Space 3)
    (one : finrank ℝ (Submodule.span ℝ (symmetricFlatDirections (chartFunction i (B 0)) x)) ≤ 1)
    (other : finrank ℝ (Submodule.span ℝ (symmetricFlatDirections (chartFunction i (B 1)) x)) ≤ 2) :
    gnomonic i x ∈ (mixedAreaMeasure (Fin.cons (ballBody _) B)).toMeasure.support := by
  apply mem_ball_support_of_tail B _ _ (ball_support_four B)
  apply (gnomonic_extreme_iff i B x).mpr
  let F (j) := chartFunction i (B j)
  intro I nonempty
  have le (j) (hj : j ∈ I) : finrank ℝ (Submodule.span ℝ (symmetricFlatDirections (∑ k ∈ I, F k) x)) ≤
      finrank ℝ (Submodule.span ℝ (symmetricFlatDirections (F j) x)) := Submodule.finrank_mono
    (Submodule.span_mono (fun d hd => ((flat_sum_univ_iff F (fun k => convexOn_chartFunction i _) I x d).mp hd) j hj))
  change finrank ℝ (Submodule.span ℝ (symmetricFlatDirections (∑ k ∈ I, F k) x)) + I.card ≤ 3
  have bound : I.card ≤ 2 := I.card_le_univ.trans_eq (Fintype.card_fin _)
  by_cases big : I.card=2
  · have univ := I.eq_univ_of_card (big.trans (Fintype.card_fin 2).symm)
    have h := (le 0 (univ ▸ Finset.mem_univ _)).trans one
    omega
  · obtain ⟨j,hj⟩ := nonempty
    have limit (k : Fin 2) : finrank ℝ (Submodule.span ℝ (symmetricFlatDirections (F k) x)) ≤ 2 := by
      fin_cases k
      · exact one.trans (by decide)
      · exact other
    have h := (le j hj).trans (limit j)
    omega

end AFEquality.Extrusion
