/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RepeatedPairSupport

/-! The planar-chart case of the support identity for repeated references, and its
ball-reference lift. -/

noncomputable section
namespace AFEquality

/-- Every reference pair in dimension three has the Schneider support identity. -/
theorem schneider_three (C : Fin 2 → Body 3) : SchneiderFor C := by
  have eq : C = Fin.cons (C 0) (fun _ : Fin 1 => C 1) := by
    funext j
    fin_cases j <;> rfl
  rw [eq]
  exact schneiderFor_one_distinct 1 _ _

theorem ball_support_four (C : Fin 2 → Body 4) : SchneiderFor (Fin.cons (ballBody _) C) :=
  schneiderFor_cons_ball_of_projections _ (fun _ => schneider_three _)

end AFEquality
