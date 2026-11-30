/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MaximalBlockOverlap
import AFEquality.SegmentSupportCover
import AFEquality.CriticalBlockTests

/-! The common complementary support of non-point free bodies in a maximal
critical subspace, and its inclusion in the segment-sliced supports. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory FacetMatrix.SimpleFacetChart
open scoped RealInnerProductSpace NNReal
variable {n k r : ℕ}

theorem translated_include_projection (S : Submodule ℝ (Space n)) (d : Module.finrank ℝ S = r)
    (K : Body n) (inside : (affineSpan ℝ (K : Set (Space n))).direction ≤ S) :
    ∃ v, K = includeBody S d (orthogonalBody S d K) + pointBody v := by
  let i := includeCoordinates S d
  let p := orthogonalCoordinates S d
  obtain ⟨a,ha⟩ := K.nonempty
  have recover {x} (hx : x ∈ K) : i (p x)+(a-i (p a)) = x := by
    have sub : x-a ∈ S := by
      apply inside
      rw [direction_affineSpan]
      exact vsub_mem_vectorSpan ℝ (s:=(K : Set (Space n))) hx ha
    rw [← includeCoordinates_range S d] at sub
    obtain ⟨w,hw⟩ := sub
    have id : i (p (x-a)) = x-a := by rw [← hw]; exact congrArg i (project_include S d w)
    rw [map_sub,map_sub] at id
    abel_nf at id ⊢
    linear_combination (norm := abel) id
  refine ⟨a-i (p a),SetLike.ext' ?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,_,rfl,recover hx⟩
  · rintro ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,_,hy,rfl⟩
    obtain rfl : _ = _ := hy
    change i (p x)+(a-i (p a)) ∈ K
    rwa [recover hx]

set_option maxHeartbeats 1500000 in
/-- Testing inside the span of a maximal block gives a positive scalar
multiple of the fixed complementary mixed area measure. -/
theorem maximal_block_area_pushforward (C : Fin k → Body (k+2)) (hc : CriticalCollection C)
    (I : Finset (Fin k)) (hI : MaximalCriticalSet C I) (K : Body (k+2))
    (inside : (affineSpan ℝ (K : Set (Space (k+2)))).direction ≤ collectionSpan C I)
    (nonpoint : 0 < Module.finrank ℝ (affineSpan ℝ (K : Set (Space (k+2)))).direction) :
    let Y := (collectionSpan C I)ᗮ
    let c := critical_complement_dimension C I hI.2.1
    let D := orthogonalBody Y c ∘ C ∘ Iᶜ.orderEmbOfFin rfl
    ∃ s : ℝ≥0, 0 < s ∧ (mixedAreaMeasure (Fin.cons K C) : Measure (Sphere (k+2))) =
      s • (mixedAreaMeasure D : Measure _).map (includeSphere Y c) := by
  let S := collectionSpan C I
  let d := hI.2.1
  let c := critical_complement_dimension C I d
  let π := orthogonalBody Sᗮ c
  let D := π ∘ C ∘ Iᶜ.orderEmbOfFin rfl
  let p := orthogonalBody S d
  let A := p ∘ C ∘ I.orderEmbOfFin rfl
  let M := mixedVolume (Fin.cons (p K) A)
  let b : ℝ := (k+2).choose (I.card+1)
  let N : ℝ := (k+2 : ℕ)
  let Q : ℝ := (Iᶜ.card+1 : ℕ)
  have hp : 0 < M := by
    apply (mixedVolume_pos_iff_essentialCollection _).mpr
    apply essential_cons_of_critical _ (intrinsic_block_critical C I hc d)
    have img := (orthogonalCoordinates S d).toAffineMap.map_vectorSpan (s := (K : Set _))
    rw [direction_affineSpan] at nonpoint inside ⊢
    change 0 < Module.finrank ℝ (vectorSpan ℝ ((orthogonalCoordinates S d).toAffineMap '' (K : Set _)))
    have same := finrank_map_inside S (vectorSpan ℝ (K : Set (Space (k+2)))) d inside
    exact nonpoint.trans_eq (same.symm.trans (congrArg (fun T : Submodule ℝ (Space (I.card+1)) => Module.finrank ℝ T) img))
  have card := I.card_le_univ.trans_eq (Fintype.card_fin k)
  have hb : 0 < b := by dsimp only [b]; exact_mod_cast Nat.choose_pos (show I.card+1 ≤ k+2 by omega)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  let a := N*M/(Q*b)
  have pos : 0 < a := div_pos (mul_pos hN hp) (mul_pos hQ hb)
  refine ⟨⟨a,pos.le⟩,pos,?_⟩
  apply (mixedAreaMeasure_represents _).unique
  refine ⟨inferInstance,fun X => ?_⟩
  rw [integral_smul_nnreal_measure,integral_map_of_stronglyMeasurable (continuous_includeSphere _ _).measurable
    (sphereSupport X).continuous.stronglyMeasurable]
  simp_rw [sphereSupport_include]
  rw [(mixedAreaMeasure_represents D).2]
  change a * (Q * mixedVolume (Fin.cons (π X) D)) = N * afVolume X K C
  have t := afVolume_intrinsic_test C I d (p K) X
  change b * afVolume (includeBody S d (p K)) X C = M*mixedVolume (Fin.cons (π X) D) at t
  obtain ⟨v,eq⟩ := translated_include_projection S d K inside
  have same := afVolume_translate (includeBody S d (p K)) X C v
  rw [← eq] at same
  rw [afVolume_comm X K,same]
  dsimp only [a]
  field_simp [hQ.ne',hb.ne']
  linear_combination t.symm

/-- Every non-point body parallel to the block has the same ambient
measure support, spanning the whole complementary subspace. -/
theorem maximal_block_support_span (C : Fin k → Body (k+2)) (hc : CriticalCollection C)
    (I : Finset (Fin k)) (hI : MaximalCriticalSet C I) (K : Body (k+2))
    (inside : (affineSpan ℝ (K : Set (Space (k+2)))).direction ≤ collectionSpan C I)
    (nonpoint : 0 < Module.finrank ℝ (affineSpan ℝ (K : Set (Space (k+2)))).direction) :
    let Y := (collectionSpan C I)ᗮ
    let c := critical_complement_dimension C I hI.2.1
    let D := orthogonalBody Y c ∘ C ∘ Iᶜ.orderEmbOfFin rfl
    let U := (mixedAreaMeasure (Fin.cons K C) : Measure (Sphere (k+2))).support
    U = includeSphere Y c '' (mixedAreaMeasure D : Measure _).support ∧
      Submodule.span ℝ (((↑) : Sphere (k+2) → Space (k+2)) '' U) = Y := by
  let Y := (collectionSpan C I)ᗮ
  let c := critical_complement_dimension C I hI.2.1
  let D := orthogonalBody Y c ∘ C ∘ Iᶜ.orderEmbOfFin rfl
  obtain ⟨s,hs,me⟩ := maximal_block_area_pushforward C hc I hI K inside nonpoint
  dsimp only
  rw [me,support_scaled_image _ _ _ _ hs]
  refine ⟨rfl,?_⟩
  have e : ((↑) : Sphere (k+2) → Space (k+2)) '' (includeSphere Y c '' (mixedAreaMeasure D : Measure _).support) =
      (includeCoordinates Y c).toLinearMap '' (((↑) : Sphere (Iᶜ.card+1) → Space (Iᶜ.card+1)) '' (mixedAreaMeasure D : Measure _).support) := by
    rw [image_image,image_image]
    rfl
  rw [e,← Submodule.map_span,critical_area_support_spans D (complement_of_maximal_block_critical C hc I hI),
    Submodule.map_top,includeCoordinates_range]

end AFEquality.SubspaceProduct
