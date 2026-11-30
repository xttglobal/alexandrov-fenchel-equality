/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.LinearImages
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Orthonormal coordinates for the two factors of an arbitrary Euclidean subspace. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped InnerProductSpace

variable {n q r : ℕ}

/-- Coordinates of the orthogonal projection to a subspace in its chosen orthonormal basis. -/
def orthogonalCoordinates (S : Submodule ℝ (Space n)) (d : Module.finrank ℝ S = r) :
    Space n →ₗ[ℝ] Space r :=
  (((stdOrthonormalBasis ℝ S).reindex (finCongr d)).repr.toLinearEquiv.toLinearMap).comp
    S.orthogonalProjectionOnto.toLinearMap

/-- Intrinsic Euclidean body of projected points. -/
def orthogonalBody (S : Submodule ℝ (Space n)) (d : Module.finrank ℝ S = r) : Body n → Body r :=
  linearImage (orthogonalCoordinates S d)

/-- Dimension of the complementary coordinate factor. -/
theorem complement_dimension (S : Submodule ℝ (Space (q+r))) (d : Module.finrank ℝ S = r) :
    Module.finrank ℝ Sᗮ = q := by
  apply Submodule.finrank_add_finrank_orthogonal'
  simp [d, finrank_euclideanSpace, Nat.add_comm]

private def splittingIsometry (S : Submodule ℝ (Space n)) (d : Module.finrank ℝ S = r)
    (c : Module.finrank ℝ Sᗮ = q) : Space n ≃ₗᵢ[ℝ] WithLp 2 (Space q × Space r) :=
  (S.orthogonalDecomposition.trans (LinearIsometryEquiv.withLpProdCongr 2
    ((stdOrthonormalBasis ℝ S).reindex (finCongr d)).repr
    ((stdOrthonormalBasis ℝ Sᗮ).reindex (finCongr c)).repr)).trans
      (LinearIsometryEquiv.withLpProdComm 2 ℝ (Space r) (Space q))

/-- Splitting into orthonormal coordinates on the complement and the subspace, in that order. -/
def splitting (S : Submodule ℝ (Space n)) (d : Module.finrank ℝ S = r)
    (c : Module.finrank ℝ Sᗮ = q) : Space n ≃ₗ[ℝ] Space q × Space r :=
  (splittingIsometry S d c).toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ _)

@[simp] theorem splitting_apply (S : Submodule ℝ (Space n)) (d : Module.finrank ℝ S = r)
    (c : Module.finrank ℝ Sᗮ = q) (x : Space n) :
    splitting S d c x = (orthogonalCoordinates Sᗮ c x, orthogonalCoordinates S d x) := by
  simp [splitting, splittingIsometry, orthogonalCoordinates]

/-- The canonical product volume agrees with ambient Euclidean volume in orthonormal coordinates. -/
theorem splitting_preserves_volume (S : Submodule ℝ (Space n)) (d : Module.finrank ℝ S = r)
    (c : Module.finrank ℝ Sᗮ = q) (T : Set (Space n)) :
    volume (splitting S d c '' T) = volume T := by
  let em := (splittingIsometry S d c).toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Space q × Space r)).symm
  have hp : MeasurePreserving em volume volume :=
    (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod (Space q) (Space r)).comp
      (splittingIsometry S d c).measurePreserving
  change volume (em '' T) = volume T
  rw [MeasurableEquiv.image_eq_preimage_symm]
  exact hp.symm.measure_preimage_equiv T

@[simp] theorem complementCoordinates_eq_zero (S : Submodule ℝ (Space n))
    (c : Module.finrank ℝ Sᗮ = q) {x : Space n} (hx : x ∈ S) :
    orthogonalCoordinates Sᗮ c x = 0 := by
  simp [orthogonalCoordinates, Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hx]

end AFEquality.SubspaceProduct
