/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.DefectLifting
import AFEquality.PlanarRigidity

/-! The normalized composite body of arbitrary compact convex bodies. -/

noncomputable section
namespace AFEquality.SubspaceProduct

/-- In any positive-dimensional subspace the ambient mixed-volume functional of complementary
bodies is represented by one intrinsic convex body, uniquely determined modulo translation. -/
theorem composite_body {q d : ℕ}
    (S : Submodule ℝ (Space (q+d+1))) (s : Module.finrank ℝ S = d+1)
    (c : Module.finrank ℝ Sᗮ = q) (B : Fin q → Body (q+d+1)) (X : Body (q+d+1)) :
    ∃ Q : Body (d+1), (∀ A : Fin d → Body (d+1),
      ((q+d+1).factorial : ℝ) * mixedVolume (Fin.cons X (Fin.append B (includeBody S s ∘ A))) =
      ((d+1).factorial : ℝ) * mixedVolume (Fin.cons Q A)) ∧
      ∀ Q' : Body (d+1), (∀ A : Fin d → Body (d+1),
      ((q+d+1).factorial : ℝ) * mixedVolume (Fin.cons X (Fin.append B (includeBody S s ∘ A))) =
      ((d+1).factorial : ℝ) * mixedVolume (Fin.cons Q' A)) → ∃ z : Space (d+1), Q' = Q + pointBody z := by
  cases d with
  | succ m => exact composite_body_exists_unique_translate S s c B X
  | zero =>
    let A : Fin 0 → Body 1 := Fin.elim0
    let R := Fin.append B (includeBody S s ∘ A)
    let width : ℝ := ((q+0+1).factorial : ℝ) * mixedVolume (Fin.cons X R)
    have hn : 0 ≤ width := mul_nonneg (by positivity) (mixedVolume_nonneg_of_area (mixedAreaMeasure_represents _) X)
    let t := width / 2
    have ht : 0 ≤ t := by dsimp only [t]; positivity
    let Q : Body 1 := t • ballBody 1
    have val (P : Body 1) : mixedVolume (Fin.cons P A) = bodyVolume P := by
      rw [show Fin.cons P A = fun _ : Fin 1 => P from funext fun i => Fin.cases rfl (fun j => j.elim0) i,
        mixedVolume_self]
    have size : bodyVolume Q = width := by
      rw [bodyVolume_line]
      change h (t • ballBody 1) positivePole.val + h (t • ballBody 1) negativePole.val = width
      rw [h_smul ht,h_smul ht,h_unitBall,h_unitBall]
      dsimp [t]; ring
    refine ⟨Q,?_,?_⟩
    · intro E
      rw [Subsingleton.elim E A]
      change width = ((1 : ℕ).factorial : ℝ) * mixedVolume (Fin.cons Q A)
      simp [val,size]
    · intro Q' hp
      apply FacetMatrix.line_translate_of_equal_volume
      have he := hp A
      change width = ((1 : ℕ).factorial : ℝ) * mixedVolume (Fin.cons Q' A) at he
      simpa [size,val] using he.symm

end AFEquality.SubspaceProduct
