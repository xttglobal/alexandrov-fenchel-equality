/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.UpperAreaComparison
import AFEquality.PolytopalDifferences

noncomputable section
namespace AFEquality
open MeasureTheory Set
open scoped NNReal Pointwise

/-- Proper enlargement of a full-dimensional compact convex set strictly
increases its Euclidean volume. -/
theorem bodyVolume_lt_of_proper_inclusion {n : ℕ} {Q P : Body n}
    (inc : (Q : Set (Space n)) ⊆ (P : Set _)) (full : (interior (P : Set (Space n))).Nonempty)
    (proper : ¬ (P : Set (Space n)) ⊆ (Q : Set _)) : bodyVolume Q < bodyVolume P := by
  have hn : ¬ interior (P : Set (Space n)) ⊆ (Q : Set _) := by
    intro h
    have hc := closure_minimal h Q.isCompact.isClosed
    rw [P.convex.closure_interior_eq_closure_of_nonempty_interior full,P.isCompact.isClosed.closure_eq] at hc
    exact proper hc
  have nonempty : (interior (P : Set (Space n)) \ (Q : Set (Space n))).Nonempty := by
    obtain ⟨x,hx,hq⟩ := Set.not_subset.mp hn
    exact ⟨x,hx,hq⟩
  have hpos := (isOpen_interior.sdiff Q.isCompact.isClosed).measure_pos volume nonempty
  have hs : interior (P : Set (Space n)) \ (Q : Set (Space n)) ⊆
      (P : Set (Space n)) \ (Q : Set (Space n)) :=
    fun _ hx => ⟨interior_subset hx.1,hx.2⟩
  have hmeasure := hpos.trans_le (measure_mono hs)
  have hr := ENNReal.toReal_pos hmeasure.ne' (measure_ne_top_of_subset (fun _ hx => hx.1) P.isCompact.measure_ne_top)
  change 0 < volume.real ((P : Set (Space n)) \ (Q : Set (Space n))) at hr
  rw [measureReal_sdiff inc Q.isCompact.measurableSet P.isCompact.measure_ne_top] at hr
  exact sub_pos.mp hr

variable {m : ℕ}
variable (μ : (Fin (m+1) → Body (m+2)) → Measure (Sphere (m+2)))
variable (area : ∀ D, IsMixedAreaMeasure D (μ D))
include area

/-- Enlarging a summand in one slot yields a strictly larger mixed volume if
it strictly enlarges ordinary volume and both endpoint bodies occur as positive
summands of every reference slot. -/
theorem mixedVolume_lt_of_summands {P Q : Body (m+2)}
    (inc : (Q : Set (Space (m+2))) ⊆ (P : Set _)) (volumeGap : bodyVolume Q < bodyVolume P)
    (E : Fin (m+1) → Body (m+2))
    (summand : ∀ i B, (B = P ∨ B = Q) → ∃ (c : ℝ≥0) (R : Body (m+2)), 0 < c ∧ E i = c • B + R) :
    mixedVolume (Fin.cons Q E) < mixedVolume (Fin.cons P E) := by
  classical
  letI : ∀ D, IsFiniteMeasure (μ D) := fun D => (area D).1
  have hi (B : Body (m+2)) (D) : Integrable (sphereSupport B) (μ D) :=
    (sphereSupport B).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  by_contra! rev
  have zero (D : Fin (m+1) → Body (m+2)) (hD : ∀ i, D i = P ∨ D i = Q) :
      mixedVolume (Fin.cons P D) = mixedVolume (Fin.cons Q D) := by
    choose c R pos eq using fun i => summand i (D i) (hD i)
    have hdom := mixedArea_summand_domination μ area D E c fun i => ⟨R i,eq i⟩
    let f := fun u : Sphere (m+2) => sphereSupport P u - sphereSupport Q u
    have hpos (u : Sphere (m+2)) : 0 ≤ f u := sub_nonneg.mpr
      ((support_le Q (innerSL ℝ u.val)).mpr fun _ hx => le_support P _ (inc hx))
    have H := integral_mono_measure hdom (Filter.Eventually.of_forall hpos) ((hi P E).sub (hi Q E))
    change (∫ u, sphereSupport P u - sphereSupport Q u ∂((∏ i, c i) • μ D)) ≤
      ∫ u, sphereSupport P u - sphereSupport Q u ∂(μ E) at H
    rw [integral_smul_nnreal_measure, integral_sub (hi P D) (hi Q D),integral_sub (hi P E) (hi Q E),
      (area D).2, (area D).2, (area E).2, (area E).2] at H
    have cp : 0 < ((∏ i, c i : ℝ≥0) : ℝ) := by exact_mod_cast Finset.prod_pos fun i _ => pos i
    have dp : 0 < ((m+2 : ℕ) : ℝ) := by positivity
    have en : ((m+2 : ℕ) : ℝ)*mixedVolume (Fin.cons P E) -
        ((m+2 : ℕ) : ℝ)*mixedVolume (Fin.cons Q E) ≤ 0 := sub_nonpos.mpr (mul_le_mul_of_nonneg_left rev dp.le)
    have hle := H.trans en
    change ((∏ i, c i : ℝ≥0):ℝ) * _ ≤ 0 at hle
    rw [← mul_sub] at hle
    have H' := nonpos_of_mul_nonpos_right hle cp
    exact le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_right H' dp))
      (mixedVolume_mono_of_area (area D) inc)
  have same (s : Finset (Fin (m+2))) :
      mixedVolume (s.piecewise (fun _ => P) (fun _ => Q)) = bodyVolume Q := by
    induction s using Finset.induction_on with
    | empty => simp [mixedVolume_self]
    | insert i s hmem ih =>
      let D := s.piecewise (fun _ : Fin (m+2) => P) (fun _ => Q)
      have he : D i = Q := Finset.piecewise_eq_of_notMem _ _ _ hmem
      have hf := mixedVolume_update_first D i (D i)
      rw [Function.update_eq_self,he] at hf
      rw [Finset.piecewise_insert, mixedVolume_update_first]
      exact (zero _ (fun k => by
        by_cases hk : (Equiv.swap 0 i) k.succ ∈ s <;>
          simp [Fin.tail,Finset.piecewise,hk])).trans (hf.symm.trans ih)
  have eq := same Finset.univ
  rw [Finset.piecewise_univ,mixedVolume_self] at eq
  exact volumeGap.ne eq.symm

end AFEquality
