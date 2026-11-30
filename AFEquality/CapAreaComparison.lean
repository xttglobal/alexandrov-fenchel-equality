/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SignedInequality
import AFEquality.Sufficiency
import AFEquality.DeficientSupport

/-! The Alexandrov–Fenchel cap comparison for arbitrary
bodies, including the zero mixed-volume case. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory

private theorem essential_cons_of_large_rank {n k : ℕ} (L : Body n) (C : Fin k → Body n)
    (rank : k+1 ≤ Module.finrank ℝ (affineSpan ℝ (L : Set (Space n))).direction)
    (h : EssentialCollection C) : EssentialCollection (Fin.cons L C) := by
  classical
  intro I
  by_cases hz : 0 ∈ I
  · let A : Fin (k+1) → Body n := Fin.cons L C
    have mono : collectionRank A {0} ≤ collectionRank A I :=
      Submodule.finrank_mono (collectionSpan_mono A (Finset.singleton_subset_iff.mpr hz))
    rw [collectionRank_singleton] at mono
    change Module.finrank ℝ (affineSpan ℝ (L : Set (Space n))).direction ≤ collectionRank A I at mono
    exact ((I.card_le_univ.trans_eq (Fintype.card_fin _)).trans rank).trans mono
  · have sub : I ⊆ Finset.univ.map (Fin.succEmb k) := by
      intro j hj
      obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (fun e => hz (e ▸ hj))
      exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    obtain ⟨J,_,rfl⟩ := Finset.subset_map_iff.mp sub
    rw [Finset.card_map,collectionRank,collectionSpan,Finset.sup_map]
    exact h J

/-- Enlarging a body of codimension at most one to a body with
interior, keeping its support heights on the original mixed area support,
preserves the whole mixed area measure. -/
theorem area_eq_of_enlargement_on_support {m : ℕ} (C : Fin m → Body (m+2)) (K P : Body (m+2))
    (incl : (K : Set (Space (m+2))) ⊆ P) (full : (interior (P : Set (Space (m+2)))).Nonempty)
    (rank : m+1 ≤ Module.finrank ℝ (affineSpan ℝ (K : Set (Space (m+2)))).direction)
    (agree : EqOn (sphereSupport P) (sphereSupport K)
      (mixedAreaMeasure (Fin.cons K C) : Measure (Sphere (m+2))).support) :
    (mixedAreaMeasure (Fin.cons P C)).toMeasure = (mixedAreaMeasure (Fin.cons K C)).toMeasure := by
  let μ (L : Body (m+2)) := (mixedAreaMeasure (Fin.cons L C)).toMeasure
  have repr (L : Body (m+2)) : IsMixedAreaMeasure (Fin.cons L C) (μ L) := mixedAreaMeasure_represents _
  have pair : afVolume P K C = afVolume K K C := by
    have integ : (∫ u, sphereSupport P u ∂μ K) = ∫ u, sphereSupport K u ∂μ K :=
      integral_congr_ae (Filter.mem_of_superset Measure.support_mem_ae (fun _ hu => agree hu))
    rw [(repr K).2,(repr K).2] at integ
    exact mul_left_cancel₀ (by positivity : ((m+2:ℕ):ℝ) ≠ 0) integ
  by_cases sufficient : EssentialCollection C
  · have cross : 0 < afVolume P K C := (mixedVolume_pos_iff_essentialCollection _).mpr
      ((essentialCollection_cons_full_iff (le_refl _) P full _).mpr (essential_cons_of_large_rank K C rank sufficient))
    obtain ⟨neg,kernel⟩ := primitive_signed_form_and_kernel C P K K (pair ▸ cross) pair
    apply kernel.mp
    have le : afVolume K P C ≤ afVolume P P C := mixedVolume_mono_of_area (repr P) incl
    rw [afVolume_comm K P] at le
    linarith
  · have zero (L : Body (m+2)) : μ L = 0 := (repr L).unique
      (mixedAreaMeasure_zero_of_not_essential _ (fun h => sufficient (essentialCollection_tail _ _ h)))
    exact (zero P).trans (zero K).symm

/-- Equal mixed area measures of nested bodies give equal heights on the
mixed support for every replacement body. Together with the enlargement
above this is the propagation step of the cap comparison. -/
theorem enlargement_eq_on_every_support {m : ℕ} (C : Fin m → Body (m+2)) (K P : Body (m+2))
    (incl : (K : Set (Space (m+2))) ⊆ P)
    (eq : (mixedAreaMeasure (Fin.cons P C)).toMeasure = (mixedAreaMeasure (Fin.cons K C)).toMeasure)
    (L : Body (m+2)) : EqOn (sphereSupport P) (sphereSupport K)
      (mixedAreaMeasure (Fin.cons L C) : Measure (Sphere (m+2))).support := by
  let μ (T : Body (m+2)) := (mixedAreaMeasure (Fin.cons T C)).toMeasure
  have repr (T : Body (m+2)) : IsMixedAreaMeasure (Fin.cons T C) (μ T) := mixedAreaMeasure_represents _
  let f := sphereSupport P-sphereSupport K
  have pos (u : Sphere (m+2)) : 0 ≤ f u := sub_nonneg.mpr <| (support_le K (innerSL ℝ u.val)).mpr
    (fun z hz => le_support P _ (incl hz))
  have integ (T : Body (m+2)) : Integrable (sphereSupport T) (μ L) :=
    (sphereSupport T).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have zero : ∫ u, f u ∂μ L = 0 := by
    change (∫ u, sphereSupport P u-sphereSupport K u ∂μ L)=0
    rw [integral_sub (integ P) (integ K),area_reciprocity μ repr P L,area_reciprocity μ repr K L]
    change (∫ u, sphereSupport L u ∂(mixedAreaMeasure (Fin.cons P C)).toMeasure) -
      (∫ u, sphereSupport L u ∂(mixedAreaMeasure (Fin.cons K C)).toMeasure) = 0
    rw [eq,sub_self]
  have ae := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall pos)
    (show Integrable (fun u => f u) (μ L) from (integ P).sub (integ K))).mp zero
  have on := Measure.support_subset_of_isClosed (μ := μ L) (isClosed_eq f.continuous continuous_const) ae
  exact fun _ hu => sub_eq_zero.mp (on hu)

end AFEquality
