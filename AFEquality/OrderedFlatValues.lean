/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.LocalFlatDirections
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! The one-dimensional parameter and the countable jumps of an ordered
family of common flats. -/

noncomputable section
namespace AFEquality.Separator
open Set Metric MeasureTheory Filter
open scoped Topology

/-- On a coordinatewise ordered subset of a finite product, the sum of
the coordinates parametrizes the set with a 1-Lipschitz inverse. -/
theorem dimH_ordered_coordinates {ι : Type*} [Fintype ι] (C : Set (ι → ℝ))
    (chain : ∀ a ∈ C, ∀ b ∈ C, a ≤ b ∨ b ≤ a) : dimH C ≤ 1 := by
  classical
  let s (a : ι → ℝ) := ∑ i, a i
  let g (t : ℝ) := if h : t ∈ s '' C then h.choose else 0
  have rep {t} (h : t ∈ s '' C) : g t ∈ C ∧ s (g t) = t := by
    simpa only [g,dif_pos h] using h.choose_spec
  have bound {a b : ι → ℝ} (h : a ≤ b) : dist a b ≤ dist (s a) (s b) := by
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro j
    have total : s a ≤ s b := Finset.sum_le_sum fun i _ => h i
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (h j)),Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr total)]
    have le := Finset.single_le_sum (f := fun i => b i-a i)
      (fun i _ => sub_nonneg.mpr (h i)) (Finset.mem_univ j)
    rw [Finset.sum_sub_distrib] at le
    change _ ≤ -((∑ i, a i)-(∑ i, b i))
    linarith
  have metric {a b} (ha : a ∈ C) (hb : b ∈ C) : dist a b ≤ dist (s a) (s b) := by
    rcases chain a ha b hb with h | h
    · exact bound h
    · simpa only [dist_comm b a,dist_comm (s b) (s a)] using bound h
  have lip : LipschitzOnWith 1 g (s '' C) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    simpa only [(rep hu).2,(rep hv).2,NNReal.coe_one,one_mul] using metric (rep hu).1 (rep hv).1
  have sub : C ⊆ g '' (s '' C) := by
    intro a ha
    have h := mem_image_of_mem s ha
    refine ⟨s a,h,dist_le_zero.mp ?_⟩
    simpa only [(rep h).2,dist_self] using metric (rep h).1 ha
  exact (dimH_mono sub).trans (lip.dimH_image_le.trans ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ))

set_option maxHeartbeats 850000 in
/-- Composing the six ordered slope coordinates with the inverse frame and
two locally Lipschitz separators gives a planar Lebesgue-null set. -/
theorem null_ordered_separator_pairs {ι : Type*} [Fintype ι] (C : Set (ι → ℝ))
    (chain : ∀ a ∈ C, ∀ b ∈ C, a ≤ b ∨ b ≤ a) (f : (ι → ℝ) → ℝ × ℝ)
    (hf : LocallyLipschitz f) : volume (f '' C) = 0 := by
  have le : dimH (f '' C) ≤ dimH C := by
    apply dimH_image_le_of_locally_lipschitzOn
    intro x _
    obtain ⟨K,t,ht,lip⟩ := hf x
    exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,lip⟩
  rw [← hausdorffMeasure_prod_real]
  apply hausdorffMeasure_of_dimH_lt (d := (2:NNReal))
  exact (le.trans (dimH_ordered_coordinates C chain)).trans_lt (by norm_num)

/-- Only countably many separated fibers can have more than one value in
any given direction. No measurability of the family is needed. -/
theorem countable_separated_jumps {α : Type*} (K : α → Set ℝ)
    (order : ∀ i j, i ≠ j → (∀ a ∈ K i, ∀ b ∈ K j, a ≤ b) ∨
      (∀ a ∈ K i, ∀ b ∈ K j, b ≤ a)) :
    {i | ∃ a ∈ K i, ∃ b ∈ K i, a < b}.Countable := by
  classical
  let J := {i | ∃ a ∈ K i, ∃ b ∈ K i, a < b}
  choose a ha b hb lt using fun i : J => i.property
  have disj : (univ : Set J).PairwiseDisjoint (fun i => Ioo (a i) (b i)) := by
    intro i _ j _ ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases order i.val j.val (fun e => ne (Subtype.ext e)) with lo | hi
    · exact (lo _ (hb i) _ (ha j)).not_gt (hy.1.trans hx.2)
    · exact (hi _ (ha i) _ (hb j)).not_gt (hx.1.trans hy.2)
  have small := disj.countable_of_isOpen (fun _ _ => isOpen_Ioo) (fun i _ => nonempty_Ioo.mpr (lt i))
  exact Set.countable_univ_iff.mp small

/-- Ordered intersections on any one transversal order all subgradients
at the two intersections in the direction of that transversal. -/
theorem subgradient_order_on_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {φ : E → ℝ} {z v : E} {s t : ℝ} (hlt : s < t)
    {p q : E →L[ℝ] ℝ} (hp : z+s • v ∈ Parabolic.contactSet Ω φ p)
    (hq : z+t • v ∈ Parabolic.contactSet Ω φ q) : p v ≤ q v := by
  have l := hp.2 _ hq.1
  have r := hq.2 _ hp.1
  simp only [map_sub,map_add,map_smul,smul_eq_mul] at l r
  have h : 0 ≤ (t-s)*(q v-p v) := by nlinarith only [l,r]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (sub_pos.mpr hlt))

end AFEquality.Separator
