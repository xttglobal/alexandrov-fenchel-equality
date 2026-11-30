/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MixedVolume
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real

/-! Volume packing and a finite separated net in a compact Euclidean set. -/
noncomputable section
namespace AFEquality
open Set Metric MeasureTheory
open scoped NNReal ENNReal Function
variable {n : ℕ}

theorem card_mul_radius_pow_le {ι : Type*} [Fintype ι] (points : ι → Space n)
    {q R : ℝ} (hq : 0 < q) (hR : 0 ≤ R) (bound : ∀ i, ‖points i‖ ≤ R)
    (sep : ∀ i j, i ≠ j → q+q < dist (points i) (points j)) :
    (Fintype.card ι : ℝ) * q^n ≤ (R+q)^n := by
  let B := fun i => closedBall (points i) q
  have disj : Pairwise (Disjoint on B) := fun i j h => closedBall_disjoint_closedBall (sep i j h)
  have sub : (⋃ i, B i) ⊆ closedBall 0 (R+q) := by
    apply iUnion_subset
    intro i x hx
    change dist x (points i) ≤ q at hx
    have h := dist_triangle x (points i) 0
    rw [dist_zero_right,dist_zero_right] at h
    exact mem_closedBall_zero_iff.mpr (by linarith [bound i])
  have hrq : 0 ≤ R+q := add_nonneg hR hq.le
  have hh := measureReal_mono (μ := volume) sub (isCompact_closedBall _ _).measure_lt_top.ne
  rw [measureReal_iUnion_fintype disj (fun _ => measurableSet_closedBall)
    (fun _ => (isCompact_closedBall _ _).measure_lt_top.ne)] at hh
  simp only [B,Measure.addHaar_real_closedBall' volume _ hq.le,
    Measure.addHaar_real_closedBall' volume _ hrq,finrank_euclideanSpace,Fintype.card_fin,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  have hu : 0 < volume.real (closedBall (0 : Space n) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne' (isCompact_closedBall _ _).measure_lt_top.ne
  exact le_of_mul_le_mul_right (by simpa only [mul_assoc] using hh) hu

theorem exists_finite_separated_net {S : Set (Space n)} (hS : IsCompact S)
    {q : ℝ} (hq : 0 < q) : ∃ F : Finset (Space n), (↑F : Set _) ⊆ S ∧
      (∀ x ∈ F, ∀ y ∈ F, x ≠ y → q < dist x y) ∧
      ∀ x ∈ S, ∃ y ∈ F, dist x y ≤ 2*q := by
  classical
  obtain ⟨D,hDS,hD,hcov⟩ := finite_approx_of_totallyBounded hS.totallyBounded q hq
  let ε : ℝ≥0 := ⟨q,hq.le⟩
  let C := maximalSeparatedSet ε D
  have hCD : C ⊆ D := maximalSeparatedSet_subset
  have hc : C.Finite := hD.subset hCD
  have hn : packingNumber ε D ≠ ⊤ := ((packingNumber_le_encard_self D).trans_lt hD.encard_lt_top).ne
  refine ⟨hc.toFinset,by simpa using hCD.trans hDS,?_,?_⟩
  · intro x hx y hy hne
    have he := isSeparated_maximalSeparatedSet (ε := ε) (A := D)
      (hc.mem_toFinset.mp hx) (hc.mem_toFinset.mp hy) hne
    change (ε:ℝ≥0∞) < edist x y at he
    rw [← coe_nnreal_ennreal_nndist,ENNReal.coe_lt_coe] at he
    exact he
  · intro x hx
    obtain ⟨y,hy,hxy⟩ : ∃ y ∈ D, dist x y < q := by
      simpa only [mem_iUnion, exists_prop, mem_ball] using hcov hx
    obtain ⟨z,hz,hyz⟩ := isCover_maximalSeparatedSet hn hy
    have hd : dist y z ≤ q := edist_le_coe.mp hyz
    exact ⟨z,hc.mem_toFinset.mpr hz,by linarith [dist_triangle x y z]⟩

end AFEquality
