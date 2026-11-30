/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MixedVolume

/-! Covariance of Euclidean mixed volume under linear maps, including singular maps. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory
variable {n : ℕ}

def linearImage {m : ℕ} (A : Space n →ₗ[ℝ] Space m) (K : Body n) : Body m :=
  ⟨A '' (K : Set _),K.convex.linear_image A,K.isCompact.image A.continuous_of_finiteDimensional,
    K.nonempty.image A⟩

@[simp] theorem linearImage_add {m : ℕ} (A : Space n →ₗ[ℝ] Space m) (K L : Body n) :
    linearImage A (K+L) = linearImage A K + linearImage A L := SetLike.coe_injective (Set.image_add A)

@[simp] theorem linearImage_zero {m : ℕ} (A : Space n →ₗ[ℝ] Space m) :
    linearImage A 0 = 0 := by
  apply SetLike.coe_injective
  change A '' {0} = {0}
  simp

theorem bodyVolume_linearImage (A : Space n →ₗ[ℝ] Space n) (K : Body n) :
    bodyVolume (linearImage A K) = |LinearMap.det A| * bodyVolume K := by
  change (volume (A '' (K : Set _))).toReal = _
  rw [Measure.addHaar_image_linearMap,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

private theorem differences_linearImage (A : Space n →ₗ[ℝ] Space n) (L : List (Body n)) (K : Body n) :
    volumeDifferences (L.map (linearImage A)) (linearImage A K) =
      |LinearMap.det A| * volumeDifferences L K := by
  induction L generalizing K with
  | nil => exact bodyVolume_linearImage A K
  | cons P L ih =>
    change volumeDifferences (L.map (linearImage A)) (linearImage A K + linearImage A P) -
      volumeDifferences (L.map (linearImage A)) (linearImage A K) = _
    rw [← linearImage_add,ih,ih,← mul_sub]
    rfl

/-- The absolute determinant is the single common factor for all mixed-volume terms. -/
theorem mixedVolume_linearImage (A : Space n →ₗ[ℝ] Space n) (D : Fin n → Body n) :
    mixedVolume (linearImage A ∘ D) = |LinearMap.det A| * mixedVolume D := by
  unfold mixedVolume
  rw [← List.map_ofFn]
  conv_lhs => rw [← linearImage_zero A,differences_linearImage]
  ring

end AFEquality
