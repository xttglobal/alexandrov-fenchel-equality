/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.Statements

namespace AFEquality

variable {k n : ℕ}

theorem differences_translate_slot (A : Body n) (Ks : List (Body n)) (v : Space n) :
    volumeDifferences ((A + pointBody v) :: Ks) = volumeDifferences (A :: Ks) := by
  funext P
  change volumeDifferences Ks (P+(A+pointBody v)) - volumeDifferences Ks P = _
  rw [← add_assoc, volumeDifferences_add_point]
  rfl

theorem afVolume_comm (K L : Body (k+2)) (C : Fin k → Body (k+2)) :
    afVolume K L C = afVolume L K C := by
  unfold afVolume mixedVolume
  simp only [List.ofFn_cons]
  rw [volumeDifferences_perm (List.Perm.swap _ _ _)]

@[simp] theorem afVolume_translate (K L : Body (k+2)) (C : Fin k → Body (k+2))
    (v : Space (k+2)) : afVolume (K + pointBody v) L C = afVolume K L C := by
  unfold afVolume mixedVolume
  simp only [List.ofFn_cons, differences_translate_slot]

@[simp] theorem afVolume_translate_right (K L : Body (k+2)) (C : Fin k → Body (k+2))
    (v : Space (k+2)) : afVolume K (L + pointBody v) C = afVolume K L C := by
  rw [afVolume_comm, afVolume_translate, afVolume_comm]

/-- Translates give both sides of the equality characterization for every reference tuple. -/
theorem translated_pair (L : Body (k+2)) (v : Space (k+2)) (C : Fin k → Body (k+2))
    (s : Set (Sphere (k+2))) :
    AFEqualityCase (L + pointBody v) L C ∧ EqualityOn C (L + pointBody v) L s := by
  constructor
  · simp [AFEqualityCase, pow_two]
  · refine ⟨1, zero_lt_one, v, 0, Fin.elim0, Fin.elim0, fun i => i.elim0, ?_⟩
    simp [Set.EqOn]

end AFEquality
