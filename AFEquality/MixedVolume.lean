/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.Geometry
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Polarization of Euclidean Lebesgue volume by successive Minkowski differences. -/

noncomputable section

namespace AFEquality

open MeasureTheory
open scoped Pointwise NNReal

variable {n : ℕ}

def bodyVolume (K : Body n) : ℝ := volume.real (K : Set (Space n))

def volumeDifferences (Ks : List (Body n)) : Body n → ℝ :=
  Ks.foldr fwdDiff bodyVolume

/-- Each difference inserts one argument. Division by the factorial normalizes the diagonal. -/
def mixedVolume (Ks : Fin n → Body n) : ℝ :=
  volumeDifferences (List.ofFn Ks) 0 / n.factorial

theorem volumeDifferences_perm {Ks Ls : List (Body n)} (p : Ks.Perm Ls) :
    volumeDifferences Ks = volumeDifferences Ls := by
  induction p with
  | nil => rfl
  | cons a p ih => exact congrArg (fwdDiff a) ih
  | swap a b l =>
    funext K
    simp [volumeDifferences, fwdDiff, add_right_comm]
    abel
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem mixedVolume_perm (Ks : Fin n → Body n) (σ : Equiv.Perm (Fin n)) :
    mixedVolume (Ks ∘ σ) = mixedVolume Ks := by
  unfold mixedVolume
  rw [volumeDifferences_perm (σ.ofFn_comp_perm Ks)]

theorem bodyVolume_nsmul (K : Body n) (j : ℕ) :
    bodyVolume (j • K) = (j : ℝ) ^ n * bodyVolume K := by
  have hh : j • K = (j : ℝ≥0) • K := (Nat.cast_smul_eq_nsmul ℝ≥0 j K).symm
  rw [hh]
  change (volume ((j : ℝ) • (K : Set (Space n)))).toReal = _
  rw [Measure.addHaar_smul_of_nonneg _ (Nat.cast_nonneg j), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp [bodyVolume, measureReal_def, finrank_euclideanSpace]

private theorem volumeDifferences_repeated (K : Body n) (k j : ℕ) :
    volumeDifferences (List.replicate k K) (j • K) =
      (fwdDiff (1 : ℝ))^[k] (fun t : ℝ => (bodyVolume K) • t ^ n) (j : ℝ) := by
  induction k generalizing j with
  | zero => simp [volumeDifferences, bodyVolume_nsmul, mul_comm]
  | succ k ih =>
    rw [List.replicate_succ, Function.iterate_succ_apply', fwdDiff]
    change volumeDifferences (List.replicate k K) (j • K + K) -
        volumeDifferences (List.replicate k K) (j • K) = _
    rw [← succ_nsmul, ih, ih, Nat.cast_succ]

/-- The diagonal recovers ordinary Euclidean volume, including for lower-dimensional bodies. -/
theorem mixedVolume_self (K : Body n) : mixedVolume (fun _ => K) = bodyVolume K := by
  have h := volumeDifferences_repeated K n 0
  simp only [zero_nsmul, Nat.cast_zero] at h
  unfold mixedVolume
  rw [List.ofFn_const, h]
  change ((fwdDiff (1 : ℝ))^[n] (bodyVolume K • (fun t : ℝ => t ^ n))) 0 / _ = _
  rw [fwdDiff_iter_const_smul, fwdDiff_iter_eq_factorial]
  simp [Pi.smul_apply, smul_eq_mul, Nat.factorial_ne_zero]

theorem bodyVolume_add_point (K : Body n) (v : Space n) :
    bodyVolume (K + pointBody v) = bodyVolume K := by
  change (volume ((K : Set (Space n)) + {v})).toReal = _
  simp [Set.add_singleton, bodyVolume, measureReal_def, Set.image_add_right]

theorem volumeDifferences_add_point (Ks : List (Body n)) (K : Body n) (v : Space n) :
    volumeDifferences Ks (K + pointBody v) = volumeDifferences Ks K := by
  induction Ks generalizing K with
  | nil => exact bodyVolume_add_point K v
  | cons b bs ih =>
    change volumeDifferences bs (K + pointBody v + b) - volumeDifferences bs (K + pointBody v) = _
    rw [add_right_comm, ih, ih]
    rfl

theorem volumeDifferences_point {Ks : List (Body n)} {v : Space n} (hv : pointBody v ∈ Ks) :
    volumeDifferences Ks = 0 := by
  induction Ks with
  | nil => simp at hv
  | cons a as ih =>
    rcases List.mem_cons.mp hv with rfl | hmem
    · funext K
      exact sub_eq_zero.mpr (volumeDifferences_add_point as K v)
    · change fwdDiff a (volumeDifferences as) = _
      rw [ih hmem]
      ext x
      simp [fwdDiff]

theorem mixedVolume_point {Ks : Fin n → Body n} (i : Fin n) (v : Space n)
    (hv : Ks i = pointBody v) : mixedVolume Ks = 0 := by
  have hmem : pointBody v ∈ List.ofFn Ks := List.mem_ofFn.mpr ⟨i, hv⟩
  simp [mixedVolume, volumeDifferences_point hmem]

end AFEquality
