/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.TranslatedBoundaryHull
import AFEquality.RuledEnvelopeSimplex

/-! A partner simplex in the comparison support on every prescribed
chart sphere. One simplex works for all supporting covectors at the
point. -/

noncomputable section
namespace AFEquality.Extrusion
open Set Metric MeasureTheory Module Parabolic

theorem partner_simplex_on_chart_sphere (i : Fin 4) (K : Body 4) (C : Fin 2 → Body 4)
    (a : Space 3) {r : ℝ} (x : Space 3) (inside : x ∈ ball a r)
    (zero : (mixedAreaMeasure (Fin.cons K C)).toMeasure (gnomonic i '' ball a r)=0)
    (one : finrank ℝ (Submodule.span ℝ (symmetricFlatDirections (chartFunction i (C 0)) x)) ≤ 1)
    (two : finrank ℝ (Submodule.span ℝ (symmetricFlatDirections (chartFunction i (C 1)) x)) ≤ 2) :
    let M := gnomonic i ⁻¹' (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support
    let f := chartFunction i K
    x ∈ M ∧ ∃ k : ℕ, 2 ≤ k ∧ k ≤ 4 ∧ ∃ v : Fin k → Space 3, AffineIndependent ℝ v ∧
      (∀ j, v j ∈ sphere a r ∩ M) ∧ x ∈ intrinsicInterior ℝ (convexHull ℝ (range v)) ∧
      (∀ p ∈ subgradOn univ f x, convexHull ℝ (range v) ⊆ contactSet univ f p) ∧
      ∃ b c, b ≠ c ∧ √2 * infDist x (sphere a r) ≤ dist (v b) (v c) := by
  classical
  intro M f
  have mem := pair_comparison_support i C x one two
  have cf := convexOn_chartFunction i K
  obtain ⟨p,hp⟩ := subgradOn_nonempty isOpen_univ cf (mem_univ x)
  obtain ⟨ι,hι,z,w,vertex,ind,pos,total,bar⟩ := eq_pos_convex_span_of_mem_convexHull
    (mixed_contact_hull_on_chart_sphere i K C a x inside zero mem hp)
  let e := (Fintype.equivFin ι).symm
  let v := z ∘ e
  let weights := w ∘ e
  have positive (j) : 0 < weights j := pos (e j)
  have sum : ∑ j, weights j=1 := (e.sum_comp w).trans total
  have center : ∑ j, weights j • v j=x := (e.sum_comp (fun j => w j • z j)).trans bar
  have points (j) := vertex (mem_range_self (e j))
  have rel := positive_barycenter_mem_intrinsicInterior v weights positive sum center
  obtain ⟨b,c,unequal,far⟩ := spread_of_boundary_vertices v weights inside (fun j => (points j).1.1) positive sum center
  have rank := (vectorSpan ℝ (range z)).finrank_le
  rw [finrank_euclideanSpace_fin] at rank
  refine ⟨mem,Fintype.card ι,by have := b.isLt; have := c.isLt; have := Fin.val_ne_of_ne unequal; omega,
    ind.card_le_finrank_succ.trans (by omega),v,ind.comp_embedding e.toEmbedding,fun j => (points j).1,rel,?_,b,c,unequal,far⟩
  let S := convexHull ℝ (range v)
  have contact : S ⊆ contactSet univ f p := convexHull_min (by rintro _ ⟨j,rfl⟩; exact (points j).2) (convex_contactSet cf p)
  have aff : EqOn f (fun y => p y+(f x-p x)) S := by
    intro y hy
    linarith only [contact_intercept (contact hy) (show x ∈ contactSet univ f p from ⟨trivial,hp⟩)]
  intro q hq y hy
  exact ⟨trivial,(subgradOn_saturates_affine_piece isOpen_univ (subset_univ S) cf p _ aff rel hq y ⟨subset_closure hy,trivial⟩).2⟩

end AFEquality.Extrusion
