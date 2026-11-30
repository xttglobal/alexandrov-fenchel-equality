/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SubcriticalPairing
import AFEquality.SubspaceSphere

/-! Exact pushforward of the mixed area measure in the subcritical reduction. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped NNReal RealInnerProductSpace

variable {n q k : ℕ}

/-- The intrinsic mixed volume on the maximal rank-equal subspace, divided by the area-measure
binomial coefficient. This is the common scalar for every free-slot area measure. -/
def subcriticalAreaScale (C : Fin k → Body (k+2)) (I : Finset (Fin k)) (d : collectionRank C I = I.card) : ℝ≥0 :=
  (mixedVolume (orthogonalBody (collectionSpan C I) d ∘ C ∘ I.orderEmbOfFin rfl)).toNNReal /
    ((k+1).choose I.card : ℝ≥0)

theorem subcriticalAreaScale_pos (C : Fin k → Body (k+2)) (I : Finset (Fin k)) (d : collectionRank C I = I.card)
    (hc : EssentialCollection C) : 0 < subcriticalAreaScale C I d := by
  have hk := I.card_le_univ.trans_eq (Fintype.card_fin k)
  apply div_pos (Real.toNNReal_pos.mpr (intrinsic_mixedVolume_pos C I d hc))
  exact_mod_cast Nat.choose_pos (show I.card ≤ k+1 by omega)

/-- The canonical mixed area measure with any free body is the scaled pushforward of the canonical
measure of the projected bodies. The inclusion is the isometric inclusion of the great subsphere. -/
theorem canonical_area_pushforward (C : Fin k → Body (k+2)) (I : Finset (Fin k)) (d : collectionRank C I = I.card)
    (hc : EssentialCollection C) (L : Body (k+2)) :
    let Y := (collectionSpan C I)ᗮ
    let c := pairing_complement_dimension C I d
    let π := orthogonalBody Y c
    (mixedAreaMeasure (Fin.cons L C) : Measure (Sphere (k+2))) = subcriticalAreaScale C I d •
      (mixedAreaMeasure (Fin.cons (π L) (π ∘ C ∘ Iᶜ.orderEmbOfFin rfl)) : Measure _).map (includeSphere Y c) := by
  dsimp only
  let Y := (collectionSpan C I)ᗮ
  let c := pairing_complement_dimension C I d
  let π := orthogonalBody Y c
  let D := π ∘ C ∘ Iᶜ.orderEmbOfFin rfl
  let M := mixedVolume (orthogonalBody (collectionSpan C I) d ∘ C ∘ I.orderEmbOfFin rfl)
  let b : ℝ := (k+1).choose I.card
  let B : ℝ := (k+2).choose I.card
  let N : ℝ := (k+2 : ℕ)
  let Q : ℝ := (Iᶜ.card+2 : ℕ)
  have card : Iᶜ.card + I.card = k := by simp
  have hb : b ≠ 0 := by
    change (((k+1).choose I.card : ℕ) : ℝ) ≠ 0
    exact_mod_cast (Nat.choose_pos (show I.card ≤ k+1 by omega)).ne'
  have hbN : b*N = B*Q := by
    have h := Nat.choose_mul_succ_eq (k+1) I.card
    rw [show k+1+1-I.card = Iᶜ.card+2 by omega] at h
    dsimp only [b,N,B,Q]
    exact_mod_cast h
  have hscale : (subcriticalAreaScale C I d : ℝ) = M/b := by
    simp only [subcriticalAreaScale, NNReal.coe_div,NNReal.coe_natCast,
      Real.coe_toNNReal _ (intrinsic_mixedVolume_pos C I d hc).le]
    rfl
  apply (mixedAreaMeasure_represents _).unique
  refine ⟨inferInstance,fun K => ?_⟩
  rw [integral_smul_nnreal_measure, integral_map_of_stronglyMeasurable
    (continuous_includeSphere Y c).measurable (sphereSupport K).continuous.stronglyMeasurable]
  simp_rw [sphereSupport_include]
  rw [(mixedAreaMeasure_represents (Fin.cons (π L) D)).2]
  change (subcriticalAreaScale C I d : ℝ) * (Q * afVolume (π K) (π L) D) = N * afVolume K L C
  rw [hscale, div_mul_eq_mul_div, div_eq_iff hb]
  have hp : B * afVolume K L C = M * afVolume (π K) (π L) D := afVolume_rank_equal_product C I d K L
  calc M * (Q * afVolume (π K) (π L) D) = Q * (M * afVolume (π K) (π L) D) := by ring
       _ = Q * (B * afVolume K L C) := by rw [hp]
       _ = (b*N) * afVolume K L C := by rw [hbN]; ring
       _ = N * afVolume K L C * b := by ring

theorem support_scaled_image (S : Submodule ℝ (Space n)) (d : Module.finrank ℝ S = q)
    (μ : Measure (Sphere q)) (s : ℝ≥0) (hs : 0 < s) :
    (s • μ.map (includeSphere S d)).support = includeSphere S d '' μ.support := by
  let U := includeSphere S d '' μ.support
  have hclosed : IsClosed U := (Measure.isClosed_support.isCompact.image (continuous_includeSphere S d)).isClosed
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed hclosed
    change (s • μ.map (includeSphere S d)) Uᶜ = 0
    rw [Measure.coe_nnreal_smul_apply,Measure.map_apply (continuous_includeSphere S d).measurable hclosed.isOpen_compl.measurableSet]
    have hz : μ ((includeSphere S d) ⁻¹' Uᶜ) = 0 :=
      measure_mono_null (fun x hx h => hx (mem_image_of_mem _ h)) Measure.measure_compl_support
    rw [hz,mul_zero]
  · rintro _ ⟨u,hu,rfl⟩
    rw [Measure.support_eq_forall_isOpen]
    intro V hV hVo
    rw [Measure.coe_nnreal_smul_apply,Measure.map_apply (continuous_includeSphere S d).measurable hVo.measurableSet]
    exact ENNReal.mul_pos_iff.mpr ⟨by exact_mod_cast hs,
      (Measure.mem_support_iff_forall _).mp hu _ ((hVo.preimage (continuous_includeSphere S d)).mem_nhds hV)⟩

/-- The ambient supported directions are exactly the image of the supported directions in the
critical orthogonal complement. -/
theorem canonical_ball_support_image (C : Fin k → Body (k+2)) (I : Finset (Fin k))
    (d : collectionRank C I = I.card) (hc : EssentialCollection C) :
    let Y := (collectionSpan C I)ᗮ
    let c := pairing_complement_dimension C I d
    let D := orthogonalBody Y c ∘ C ∘ Iᶜ.orderEmbOfFin rfl
    (mixedAreaMeasure (Fin.cons (ballBody _) C) : Measure _).support =
      includeSphere Y c '' (mixedAreaMeasure (Fin.cons (ballBody _) D) : Measure _).support := by
  dsimp only
  rw [canonical_area_pushforward C I d hc, orthogonalBody_ball,
    support_scaled_image _ _ _ _ (subcriticalAreaScale_pos C I d hc)]

/-- Equality of mixed measures, equivalently vanishing for the difference of two support functions,
is equivalent to equality of the corresponding projected measures. -/
theorem canonical_area_eq_iff_projected (C : Fin k → Body (k+2)) (I : Finset (Fin k))
    (d : collectionRank C I = I.card) (hc : EssentialCollection C) (K L : Body (k+2)) :
    let Y := (collectionSpan C I)ᗮ
    let c := pairing_complement_dimension C I d
    let π := orthogonalBody Y c
    let D := π ∘ C ∘ Iᶜ.orderEmbOfFin rfl
    (mixedAreaMeasure (Fin.cons K C) : Measure (Sphere (k+2))) = (mixedAreaMeasure (Fin.cons L C) : Measure (Sphere (k+2))) ↔
      (mixedAreaMeasure (Fin.cons (π K) D) : Measure (Sphere (Iᶜ.card+2))) = (mixedAreaMeasure (Fin.cons (π L) D) : Measure (Sphere (Iᶜ.card+2))) := by
  dsimp only
  rw [canonical_area_pushforward C I d hc K, canonical_area_pushforward C I d hc L]
  let s := subcriticalAreaScale C I d
  let Y := (collectionSpan C I)ᗮ
  let c := pairing_complement_dimension C I d
  have hm := ((continuous_includeSphere Y c).isClosedEmbedding (injective_includeSphere Y c)).measurableEmbedding
  constructor
  · intro h
    apply hm.map_injective
    have e := congrArg (fun μ : Measure (Sphere (k+2)) => s⁻¹ • μ) h
    simpa only [s, ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ (subcriticalAreaScale_pos C I d hc).ne', one_smul] using e
  · exact fun h => congrArg (fun μ : Measure _ => s • μ.map (includeSphere Y c)) h

end AFEquality.SubspaceProduct
