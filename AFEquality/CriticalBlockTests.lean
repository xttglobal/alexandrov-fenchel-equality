/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CriticalBlockGeometry

/-! Integral product, null pairs and transfer of support agreement for a critical block. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {n q k : ℕ}

/-- Support of a body included from a subspace evaluates its intrinsic support at the orthogonal
projection of the ambient direction, including when that projection is zero. -/
theorem h_includeBody (S : Submodule ℝ (Space n)) (d : Module.finrank ℝ S = q) (M : Body q) (x : Space n) :
    h (includeBody S d M) x = h M (orthogonalCoordinates S d x) := by
  change sSup ((innerSL ℝ x) '' (includeCoordinates S d '' (M : Set _))) = _
  rw [image_image]
  apply congrArg sSup (image_congr ?_)
  intro y _
  change ⟪x,includeCoordinates S d y⟫ = ⟪orthogonalCoordinates S d x,y⟫
  calc ⟪x,includeCoordinates S d y⟫ = ⟪includeCoordinates S d y,x⟫ := real_inner_comm _ _
       _ = ⟪y,orthogonalCoordinates S d x⟫ := inner_include S d y x
       _ = ⟪orthogonalCoordinates S d x,y⟫ := real_inner_comm _ _

/-- The integral of the intrinsic test against the ambient measure factors into an integral against
the block measure and the complementary mixed volume. The displayed coefficients clear denominators. -/
theorem critical_block_integral_product (C : Fin k → Body (k+2)) (I : Finset (Fin k))
    (d : collectionRank C I = I.card+1) (M : Body (I.card+1)) (X : Body (k+2)) :
    let S := collectionSpan C I
    let π := orthogonalBody Sᗮ (critical_complement_dimension C I d)
    let A := orthogonalBody S d ∘ C ∘ I.orderEmbOfFin rfl
    ((k+2).choose (I.card+1) : ℝ) * ((I.card+1 : ℕ) : ℝ) *
        (∫ u, sphereSupport (includeBody S d M) u ∂(mixedAreaMeasure (Fin.cons X C))) =
      ((k+2 : ℕ) : ℝ) * (∫ u, sphereSupport M u ∂(mixedAreaMeasure A)) *
        mixedVolume (Fin.cons (π X) (π ∘ C ∘ Iᶜ.orderEmbOfFin rfl)) := by
  dsimp only
  rw [(mixedAreaMeasure_represents _).2, (mixedAreaMeasure_represents _).2]
  have hp := afVolume_intrinsic_test C I d M X
  dsimp only at hp
  change _ * _ * (_ * afVolume _ X C) = _
  linear_combination (((I.card+1 : ℕ) : ℝ) * ((k+2 : ℕ) : ℝ)) * hp

private theorem balanced_of_equal_integral {m : ℕ} (A : Fin m → Body (m+1)) (M N : Body (m+1))
    (h : (∫ u, sphereSupport M u ∂(mixedAreaMeasure A)) = ∫ u, sphereSupport N u ∂(mixedAreaMeasure A)) :
    mixedVolume (Fin.cons M A) = mixedVolume (Fin.cons N A) := by
  rw [(mixedAreaMeasure_represents A).2, (mixedAreaMeasure_represents A).2] at h
  exact mul_left_cancel₀ (by positivity : ((m+1 : ℕ) : ℝ) ≠ 0) h

/-- A difference annihilated by the intrinsic area measure gives zero ambient signed mixed area. -/
theorem ambient_area_eq_of_intrinsic_balance (C : Fin k → Body (k+2)) (I : Finset (Fin k))
    (d : collectionRank C I = I.card+1) (M N : Body (I.card+1)) :
    let S := collectionSpan C I
    let A := orthogonalBody S d ∘ C ∘ I.orderEmbOfFin rfl
    (∫ u, sphereSupport M u ∂(mixedAreaMeasure A)) = (∫ u, sphereSupport N u ∂(mixedAreaMeasure A)) →
      (mixedAreaMeasure (Fin.cons (includeBody S d M) C) : Measure (Sphere (k+2))) =
      (mixedAreaMeasure (Fin.cons (includeBody S d N) C) : Measure (Sphere (k+2))) := by
  dsimp only
  intro h
  apply measure_ext_support
  intro X
  rw [(mixedAreaMeasure_represents _).2, (mixedAreaMeasure_represents _).2]
  congr 1
  change afVolume X _ C = afVolume X _ C
  rw [afVolume_comm X,afVolume_comm X]
  exact equal_pairings_of_intrinsic C I d M N (balanced_of_equal_integral _ _ _ h) X

/-- If two tests agree on the intrinsic support, their inclusions agree on the support of every
ambient free-slot measure. -/
theorem support_agreement_of_intrinsic (C : Fin k → Body (k+2)) (I : Finset (Fin k))
    (d : collectionRank C I = I.card+1) (M N : Body (I.card+1)) (X : Body (k+2)) :
    let S := collectionSpan C I
    let A := orthogonalBody S d ∘ C ∘ I.orderEmbOfFin rfl
    EqOn (sphereSupport M) (sphereSupport N) (mixedAreaMeasure A : Measure (Sphere (I.card+1))).support →
      EqOn (sphereSupport (includeBody S d M)) (sphereSupport (includeBody S d N))
        (mixedAreaMeasure (Fin.cons X C) : Measure (Sphere (k+2))).support := by
  dsimp only
  intro agree
  let S := collectionSpan C I
  let A := orthogonalBody S d ∘ C ∘ I.orderEmbOfFin rfl
  let κ := (mixedAreaMeasure A : Measure (Sphere (I.card+1)))
  let μ := (mixedAreaMeasure (Fin.cons X C) : Measure (Sphere (k+2)))
  let H := hullPair M N
  let j := includeBody S d
  have intr (P : Body (I.card+1)) (e : EqOn (sphereSupport P) (sphereSupport H) κ.support) :
      (∫ u, sphereSupport (j P) u ∂μ) = ∫ u, sphereSupport (j H) u ∂μ := by
    have bal := balanced_of_equal_integral A P H (integral_congr_ae
      (Filter.mem_of_superset Measure.support_mem_ae (fun _ hu => e hu)))
    rw [(mixedAreaMeasure_represents _).2, (mixedAreaMeasure_represents _).2]
    exact congrArg (fun z : ℝ => ((k+2 : ℕ) : ℝ) * z) (equal_pairings_of_intrinsic C I d P H bal X)
  have hh (u : Sphere (k+2)) : sphereSupport (j H) u = max (sphereSupport (j M) u) (sphereSupport (j N) u) := by
    change h (includeBody S d H) u.val = max (h (includeBody S d M) u.val) (h (includeBody S d N) u.val)
    simp [H,h_includeBody,h_hullPair]
  have int (P : Body (I.card+1)) : Integrable (sphereSupport (j P)) μ :=
    (sphereSupport (j P)).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have lift (P : Body (I.card+1)) (le : ∀ u, sphereSupport (j P) u ≤ sphereSupport (j H) u)
      (e : EqOn (sphereSupport P) (sphereSupport H) κ.support) :
      EqOn (sphereSupport (j P)) (sphereSupport (j H)) μ.support := by
    have ae := (integral_eq_iff_of_ae_le (int P) (int H) (Filter.Eventually.of_forall le)).mp (intr P e)
    exact Measure.support_subset_of_isClosed (isClosed_eq (sphereSupport (j P)).continuous (sphereSupport (j H)).continuous) ae
  have val (u : Sphere (I.card+1)) : sphereSupport H u = max (sphereSupport M u) (sphereSupport N u) := h_hullPair M N _
  have p := lift M (fun u => (le_max_left ..).trans_eq (hh u).symm) (fun u hu => by rw [val,agree hu,max_self])
  have q := lift N (fun u => (le_max_right ..).trans_eq (hh u).symm) (fun u hu => by rw [val,agree hu,max_self])
  exact p.trans q.symm

end AFEquality.SubspaceProduct
