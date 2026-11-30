/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.Sufficiency
import Mathlib.Data.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Comparison of mixed area measures under replacement of slots by
Minkowski summands, as used in the upper support bound. -/
noncomputable section
namespace AFEquality
open MeasureTheory Set
open scoped NNReal Pointwise

variable {m : ℕ}
variable (μ : (Fin (m+1) → Body (m+2)) → Measure (Sphere (m+2)))
variable (area : ∀ D, IsMixedAreaMeasure D (μ D))

include area

private theorem area_permute (D : Fin (m+1) → Body (m+2)) (σ : Equiv.Perm (Fin (m+1))) :
    μ (D ∘ σ) = μ D := by
  apply (area (D ∘ σ)).unique
  refine ⟨(area D).1,fun K => ?_⟩
  rw [(area D).2]
  unfold mixedVolume
  rw [List.ofFn_cons, List.ofFn_cons, volumeDifferences_perm ((σ.ofFn_comp_perm D).cons K)]

private theorem area_update_head (D : Fin (m+1) → Body (m+2)) (i : Fin (m+1)) (P : Body (m+2)) :
    μ (Function.update D i P) = μ (Fin.cons P (Fin.tail (D ∘ Equiv.swap 0 i))) := by
  classical
  let σ := Equiv.swap 0 i
  have hs : σ 0 = i := Equiv.swap_apply_left 0 i
  rw [← area_permute μ area (Function.update D i P) σ]
  congr 1
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [Function.comp_apply,hs]
  · change Function.update D i P (σ k.succ) = D (σ k.succ)
    exact Function.update_of_ne (fun he => Fin.succ_ne_zero k (σ.injective (he.trans hs.symm))) _ _

private theorem area_first_smul_add (C : Fin m → Body (m+2)) (P R : Body (m+2)) (t : ℝ≥0) :
    μ (Fin.cons (t • P+R) C) = t • μ (Fin.cons P C) + μ (Fin.cons R C) := by
  let M := fun K : Body (m+2) => μ (Fin.cons K C)
  have repr (K) : IsMixedAreaMeasure (Fin.cons K C) (M K) := area _
  letI : ∀ K, IsFiniteMeasure (M K) := fun K => (repr K).1
  change M (t • P+R) = t • M P + M R
  apply measure_ext_support
  intro K
  have hI (L Q : Body (m+2)) : Integrable (sphereSupport L) (M Q) :=
    (sphereSupport L).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [area_reciprocity M repr K (t • P+R), integral_add_measure ((hI K P).smul_measure_nnreal) (hI K R),
    integral_smul_nnreal_measure,area_reciprocity M repr K P,area_reciprocity M repr K R]
  have he (u : Sphere (m+2)) : sphereSupport (t • P+R) u = (t:ℝ) * sphereSupport P u + sphereSupport R u := by
    change h ((t:ℝ) • P+R) u.val = _
    rw [h_add,h_smul t.coe_nonneg]
    rfl
  simp_rw [he]
  rw [integral_add ((hI P K).const_mul _) (hI R K),integral_const_mul]
  rfl

theorem mixedArea_update_summand (D : Fin (m+1) → Body (m+2)) (i : Fin (m+1))
    (t : ℝ≥0) (R : Body (m+2)) :
    μ (Function.update D i (t • D i+R)) = t • μ D + μ (Function.update D i R) := by
  have first := area_update_head μ area D i (D i)
  rw [Function.update_eq_self] at first
  rw [area_update_head μ area D i (t • D i+R),area_first_smul_add μ area,
    ← first,← area_update_head μ area D i R]

/-- If each tᵢDᵢ is a Minkowski summand of Eᵢ, its product of scalar factors
gives a lower bound on the mixed area measure of E, valid on every Borel set. -/
theorem mixedArea_summand_domination (D E : Fin (m+1) → Body (m+2)) (t : Fin (m+1) → ℝ≥0)
    (summand : ∀ i, ∃ R : Body (m+2), E i = t i • D i + R) :
    (∏ i, t i) • μ D ≤ μ E := by
  classical
  have step (s : Finset (Fin (m+1))) :
      (∏ i ∈ s, t i) • μ D ≤ μ (s.piecewise E D) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      obtain ⟨R,hR⟩ := summand i
      let F := s.piecewise E D
      have he : F i = D i := Finset.piecewise_eq_of_notMem _ _ _ hi
      have eq := mixedArea_update_summand μ area F i (t i) R
      rw [he,← hR] at eq
      rw [Finset.prod_insert hi, mul_smul,Finset.piecewise_insert, eq]
      refine le_trans ?_ (Measure.le_add_right le_rfl)
      intro S
      simp only [Measure.smul_apply,ENNReal.smul_def,smul_eq_mul]
      exact mul_le_mul_right (ih S) _
  simpa only [Finset.piecewise_univ] using step Finset.univ

def groupSum {n k : ℕ} (D : Fin k → Body n) (I : Finset (Fin k)) : Body n := ∑ i ∈ I, D i

/-- The repeated area measure of a thickened pencil dominates the chosen mixed
coefficient. This uses positive summands directly, avoiding coefficient extraction. -/
theorem mixedArea_thickened_domination (D : Fin (m+1) → Body (m+2)) (I : Finset (Fin (m+1)))
    (t : ℝ≥0) :
    t ^ Iᶜ.card • μ D ≤
      μ (fun _ => groupSum D I + t • (groupSum D Iᶜ + ballBody (m+2))) := by
  classical
  let T := fun i : Fin (m+1) => if i ∈ I then (1 : ℝ≥0) else t
  have hf : Finset.univ.filter (fun i => i ∉ I) = Iᶜ := by ext i; simp
  have ht : (∏ i, T i) = t ^ Iᶜ.card := by simp [T,Finset.prod_ite,hf]
  rw [← ht]
  apply mixedArea_summand_domination μ area
  intro i
  by_cases hi : i ∈ I
  · refine ⟨groupSum D (I.erase i) + t • (groupSum D Iᶜ + ballBody _),?_⟩
    have he : D i + groupSum D (I.erase i) = groupSum D I := Finset.add_sum_erase _ _ hi
    simp only [T,if_pos hi,one_smul, ← add_assoc, he]
  · have hc := Finset.mem_compl.mpr hi
    have he : D i + groupSum D (Iᶜ.erase i) = groupSum D Iᶜ := Finset.add_sum_erase _ _ hc
    refine ⟨groupSum D I + t • (groupSum D (Iᶜ.erase i) + ballBody _),?_⟩
    simp only [T,if_neg hi,← he,smul_add]
    abel

end AFEquality
