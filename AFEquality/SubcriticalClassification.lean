/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SubcriticalMeasures
import AFEquality.DeficientSupport
import AFEquality.SupportedSufficiency

/-! Transfer of the support-function equality witnesses from the critical quotient to ambient space. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped RealInnerProductSpace

variable {k : ℕ}

private theorem positive_pairing_scale (C : Fin k → Body (k+2)) (I : Finset (Fin k))
    (d : collectionRank C I = I.card) (hc : EssentialCollection C) :
    let π := orthogonalBody (collectionSpan C I)ᗮ (pairing_complement_dimension C I d)
    let D := π ∘ C ∘ Iᶜ.orderEmbOfFin rfl
    ∃ s : ℝ, 0 < s ∧ ∀ K L, afVolume K L C = s * afVolume (π K) (π L) D := by
  dsimp only
  let a := mixedVolume (orthogonalBody (collectionSpan C I) d ∘ C ∘ I.orderEmbOfFin rfl)
  let b : ℝ := (k+2).choose I.card
  have ha : 0 < a := intrinsic_mixedVolume_pos C I d hc
  have hk := I.card_le_univ.trans_eq (Fintype.card_fin k)
  have hb : 0 < b := by
    change 0 < (((k+2).choose I.card : ℕ) : ℝ)
    exact_mod_cast Nat.choose_pos (show I.card ≤ k+2 by omega)
  refine ⟨a/b, div_pos ha hb,fun K L => ?_⟩
  apply mul_left_cancel₀ hb.ne'
  calc b * afVolume K L C = a * _ := afVolume_rank_equal_product C I d K L
       _ = b * ((a/b) * _) := by field_simp

/-- A degenerate pair in the orthogonal factor gives a degenerate pair of ambient bodies. -/
theorem degeneratePair_include (C : Fin k → Body (k+2)) (I : Finset (Fin k))
    (d : collectionRank C I = I.card) (hc : EssentialCollection C) (M N : Body (Iᶜ.card+2)) :
    let Y := (collectionSpan C I)ᗮ
    let c := pairing_complement_dimension C I d
    let D := orthogonalBody Y c ∘ C ∘ Iᶜ.orderEmbOfFin rfl
    DegeneratePair D M N → DegeneratePair C (includeBody Y c M) (includeBody Y c N) := by
  dsimp only
  intro hd
  let Y := (collectionSpan C I)ᗮ
  let c := pairing_complement_dimension C I d
  obtain ⟨s,_,hp⟩ := positive_pairing_scale C I d hc
  refine ⟨?_,?_,?_⟩
  · rintro ⟨v,hv⟩
    apply hd.1
    refine ⟨orthogonalCoordinates Y c v, ?_⟩
    simpa [Y,c] using congrArg (orthogonalBody Y c) hv
  · rw [hp]
    simp only [project_includeBody, hd.2.1, mul_zero]
  · rw [hp, hp]
    simp only [project_includeBody, orthogonalBody_ball, hd.2.2]

/-- Every projected equality witness lifts, including its translation and all its degenerate pairs. -/
theorem equalityOn_lifts (C : Fin k → Body (k+2)) (I : Finset (Fin k))
    (d : collectionRank C I = I.card) (hc : EssentialCollection C) (K L : Body (k+2)) :
    let Y := (collectionSpan C I)ᗮ
    let c := pairing_complement_dimension C I d
    let π := orthogonalBody Y c
    let D := π ∘ C ∘ Iᶜ.orderEmbOfFin rfl
    EqualityOn D (π K) (π L) (mixedAreaMeasure (Fin.cons (ballBody _) D) : Measure _).support →
      EqualityOn C K L (mixedAreaMeasure (Fin.cons (ballBody _) C) : Measure _).support := by
  dsimp only
  rintro ⟨a,ha,v,m,M,N,hd,h⟩
  let Y := (collectionSpan C I)ᗮ
  let c := pairing_complement_dimension C I d
  let π := orthogonalBody Y c
  let j := includeBody Y c
  refine ⟨a,ha,includeCoordinates Y c v,m,j ∘ M,j ∘ N,fun i => degeneratePair_include C I d hc _ _ (hd i),?_⟩
  rw [canonical_ball_support_image C I d hc]
  rintro _ ⟨u,hu,rfl⟩
  rw [sphereSupport_include, sphereSupport_include]
  simpa only [orthogonalBody_add,orthogonalBody_sum,Function.comp_apply,project_includeBody,
    orthogonalBody_smul,orthogonalBody_point,project_include,j,Y,c] using h hu

/-- Supported classification for critical reference tuples alone implies the complete supported
classification, including null and subcritical reference collections in every stated dimension. -/
theorem supportedClassification_of_critical
    (critical : ∀ {m : ℕ} (D : Fin m → Body (m+2)), CriticalCollection D →
      ∀ P Q : Body (m+2), 0 < afVolume P Q D → AFEqualityCase P Q D →
        EqualityOn D P Q (mixedAreaMeasure (Fin.cons (ballBody _) D) : Measure _).support) :
    SupportedClassification := by
  intro l C
  refine ⟨mixedAreaMeasure (Fin.cons (ballBody _) C),mixedAreaMeasure_represents _,?_⟩
  intro K L hp
  refine ⟨fun eq => ?_, fun dec => supported_decomposition_implies_equality C dec⟩
  have hc : EssentialCollection C := essentialCollection_tail L C
    (essentialCollection_tail K (Fin.cons L C) (essentialCollection_of_mixedVolume_pos _ hp))
  obtain ⟨I,d,_,_,hD⟩ := exists_critical_orthogonal_factor C hc
  let Y := (collectionSpan C I)ᗮ
  let c := pairing_complement_dimension C I d
  let π := orthogonalBody Y c
  let D := π ∘ C ∘ Iᶜ.orderEmbOfFin rfl
  have e := (afEqualityCase_projected_iff C I d hc K L).mp eq
  obtain ⟨s,hs,hsval⟩ := positive_pairing_scale C I d hc
  have hpos : 0 < afVolume (π K) (π L) D :=
    pos_of_mul_pos_right ((hsval K L) ▸ hp) hs.le
  exact equalityOn_lifts C I d hc K L (critical D hD (π K) (π L) hpos e)

end AFEquality.SubspaceProduct
