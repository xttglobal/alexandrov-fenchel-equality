/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CriticalSupportSpan
import AFEquality.SubcriticalClassification

/-! The supported directions in the subcritical projection span exactly the complementary subspace. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped RealInnerProductSpace

variable {n q k : ℕ}

theorem includeCoordinates_range (S : Submodule ℝ (Space n)) (d : Module.finrank ℝ S = q) :
    LinearMap.range (includeCoordinates S d).toLinearMap = S := by
  let b := ((stdOrthonormalBasis ℝ S).reindex (finCongr d)).repr
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact (b.symm y).property
  · intro hx
    refine ⟨b ⟨x,hx⟩,?_⟩
    change ((b.symm (b ⟨x,hx⟩)) : Space n) = x
    rw [b.symm_apply_apply]

/-- The ambient ball-supported directions span the orthogonal complement of the
selected subspace whenever the remaining projected references form a critical family. -/
theorem canonical_support_spans_complement (C : Fin k → Body (k+2)) (I : Finset (Fin k))
    (d : collectionRank C I = I.card) (hc : EssentialCollection C)
    (hD : CriticalCollection (orthogonalBody (collectionSpan C I)ᗮ (pairing_complement_dimension C I d) ∘
      C ∘ Iᶜ.orderEmbOfFin rfl)) :
    Submodule.span ℝ (((↑) : Sphere (k+2) → Space (k+2)) ''
      (mixedAreaMeasure (Fin.cons (ballBody _) C) : Measure (Sphere (k+2))).support) = (collectionSpan C I)ᗮ := by
  let Y := (collectionSpan C I)ᗮ
  let c := pairing_complement_dimension C I d
  let D := orthogonalBody Y c ∘ C ∘ Iᶜ.orderEmbOfFin rfl
  let U := (mixedAreaMeasure (Fin.cons (ballBody _) D) : Measure (Sphere (Iᶜ.card+2))).support
  have he : ((↑) : Sphere (k+2) → Space (k+2)) '' (includeSphere Y c '' U) =
      (includeCoordinates Y c).toLinearMap '' (((↑) : Sphere (Iᶜ.card+2) → Space (Iᶜ.card+2)) '' U) := by
    rw [image_image, image_image]
    rfl
  rw [canonical_ball_support_image C I d hc]
  change Submodule.span ℝ (((↑) : Sphere (k+2) → Space (k+2)) '' (includeSphere Y c '' U)) = Y
  rw [he, ← Submodule.map_span, critical_ball_support_spans D hD, Submodule.map_top, includeCoordinates_range]

/-- A single maximal rank-equal selection suffices simultaneously for every free test pairing,
for the entire area-measure support, and for the linear span of its supported directions. -/
theorem subcritical_reduction (C : Fin k → Body (k+2)) (hc : EssentialCollection C) :
    ∃ (I : Finset (Fin k)) (d : collectionRank C I = I.card),
      let Y := (collectionSpan C I)ᗮ
      let c := pairing_complement_dimension C I d
      let π := orthogonalBody Y c
      let D := π ∘ C ∘ Iᶜ.orderEmbOfFin rfl
      let V := mixedVolume (orthogonalBody (collectionSpan C I) d ∘ C ∘ I.orderEmbOfFin rfl)
      let U := (mixedAreaMeasure (Fin.cons (ballBody _) C) : Measure (Sphere (k+2))).support
      (∀ J, collectionRank C J = J.card → J ⊆ I) ∧ 0 < V ∧ CriticalCollection D ∧
      (∀ K L, ((k+2).choose I.card : ℝ) * afVolume K L C = V * afVolume (π K) (π L) D) ∧
      U = includeSphere Y c '' (mixedAreaMeasure (Fin.cons (ballBody _) D) : Measure (Sphere (Iᶜ.card+2))).support ∧
      Submodule.span ℝ (((↑) : Sphere (k+2) → Space (k+2)) '' U) = Y := by
  obtain ⟨I,d,hm,hpos,hD⟩ := exists_critical_orthogonal_factor C hc
  exact ⟨I,d,hm,hpos,hD,afVolume_rank_equal_product C I d,canonical_ball_support_image C I d hc,
    canonical_support_spans_complement C I d hc hD⟩

end AFEquality.SubspaceProduct
