/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PlanarAreaRigidity
import AFEquality.IntrinsicDecomposition

/-! The zero-reference base of the critical decomposition, for arbitrary planar convex bodies. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped NNReal RealInnerProductSpace

/-- Positive equality in the planar Minkowski inequality forces homothety, including for arbitrary
compact convex inputs. -/
theorem planar_homothetic_of_equality (C : Fin 0 → Body 2) (K L : Body 2)
    (hp : 0 < afVolume K L C) (he : AFEqualityCase K L C) :
    ∃ (a : ℝ), 0 < a ∧ ∃ v : Space 2, K = a • L + pointBody v := by
  let μ := fun T : Body 2 => (mixedAreaMeasure (Fin.cons T C) : Measure (Sphere 2))
  have area (T : Body 2) : IsMixedAreaMeasure (Fin.cons T C) (μ T) := mixedAreaMeasure_represents _
  obtain ⟨a,ha,eq⟩ := (equality_iff_proportional_measure μ area (fun P Q => alexandrov_fenchel 0 P Q C) K L hp).mp he
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  refine ⟨a,ha',FacetMatrix.planar_translate_of_equal_pairings K ((a:ℝ) • L) C (fun T => ?_)⟩
  have h := (area K).2 T
  rw [eq, integral_smul_nnreal_measure, (area L).2] at h
  have h' : afVolume T K C = (a : ℝ) * afVolume T L C := by
    change (a:ℝ) * (2 * afVolume T L C) = 2 * afVolume T K C at h
    linarith only [h]
  have zero : afVolume 0 T C = 0 := mixedVolume_point 0 0 rfl
  have hs := afVolume_perturb (area T) 0 L ha'.le
  have hs' : afVolume ((a:ℝ) • L) T C = (a:ℝ) * afVolume L T C := by
    simpa only [zero_add,zero] using hs
  rw [h', afVolume_comm T ((a:ℝ) • L) C, hs', afVolume_comm T L C]

/-- No intrinsic degenerate summands are needed in dimension two. -/
theorem planar_intrinsic_decomposition (C : Fin 0 → Body 2) (K L : Body 2)
    (hp : 0 < afVolume K L C) (he : AFEqualityCase K L C) (U : Set (Sphere 2)) :
    IntrinsicDecomposition C K L U := by
  obtain ⟨a,ha,v,eq⟩ := planar_homothetic_of_equality C K L hp he
  refine ⟨a,ha,v,0,Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,?_⟩
  intro u _
  rw [eq,h_add,h_point,h_smul ha.le]
  simp

/-- Only nonempty critical reference collections remain in the intrinsic-decomposition implication. -/
theorem supportedClassification_of_nonempty_critical_intrinsic
    (core : ∀ (k : ℕ) (C : Fin (k+1) → Body (k+3)), CriticalCollection C →
      ∀ K L : Body (k+3), 0 < afVolume K L C → AFEqualityCase K L C →
        IntrinsicDecomposition C K L (mixedAreaMeasure (Fin.cons (ballBody _) C) : Measure (Sphere (k+3))).support) :
    SupportedClassification := by
  apply supportedClassification_of_intrinsicDecomposition
  intro m
  cases m with
  | zero => exact fun C _ K L hp he => planar_intrinsic_decomposition C K L hp he _
  | succ k => exact core k

end AFEquality.SubspaceProduct
