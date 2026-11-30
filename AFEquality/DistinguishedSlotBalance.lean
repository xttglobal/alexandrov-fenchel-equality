/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ProjectedBlockLifts
import AFEquality.BladeAtomicMoments
import AFEquality.CriticalShaft
import AFEquality.CriticalProjectedNullity

/-! Corrections inside a projected-out critical block and conversion of
proportional signed area measures to null pairs. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory FacetMatrix FacetMatrix.SimpleFacetChart
open scoped RealInnerProductSpace
variable {n m t : ℕ}

theorem mixedVolume_first_perturb (A : Fin m → Body (m+1)) (P Q : Body (m+1)) {a : ℝ} (nonneg : 0 ≤ a) :
    mixedVolume (Fin.cons (P+a • Q) A)=mixedVolume (Fin.cons P A)+a*mixedVolume (Fin.cons Q A) := by
  let μ := (mixedAreaMeasure A).toMeasure
  let area := mixedAreaMeasure_represents A
  have int (R : Body (m+1)) : Integrable (sphereSupport R) μ :=
    (sphereSupport R).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have v := area.2 (P+a • Q)
  have id (w : Sphere (m+1)) : sphereSupport (P+a • Q) w=sphereSupport P w+a*sphereSupport Q w := by
    change h (P+a • Q) w.val=h P w.val+a*h Q w.val
    rw [h_add,h_smul nonneg]
  simp_rw [id] at v
  rw [integral_add (int P) ((int Q).const_mul a),integral_const_mul,area.2,area.2] at v
  apply mul_left_cancel₀ (show ((m+1 : ℕ) : ℝ) ≠ 0 by positivity)
  linear_combination -v

theorem linearImage_smul_real (L : Space n →ₗ[ℝ] Space t) (a : ℝ) (K : Body n) :
    linearImage L (a • K)=a • linearImage L K := by
  apply SetLike.coe_injective
  exact image_smul_set L a (K : Set (Space n))

private theorem correct_smaller_mean (A : Fin m → Body (m+1)) (K P Q : Body (m+1))
    (L : Space (m+1) →ₗ[ℝ] Space t) (van : linearImage L K=0) (pos : 0 < mixedVolume (Fin.cons K A))
    (order : mixedVolume (Fin.cons P A) ≤ mixedVolume (Fin.cons Q A)) :
    ∃ M, linearImage L M=linearImage L P ∧ mixedVolume (Fin.cons M A)=mixedVolume (Fin.cons Q A) := by
  let a := (mixedVolume (Fin.cons Q A)-mixedVolume (Fin.cons P A))/mixedVolume (Fin.cons K A)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr order) pos.le
  have az : a • (0 : Body t)=0 := by
    apply SetLike.coe_injective
    change (fun x : Space t => a • x) '' {(0:Space t)} = {0}
    rw [image_singleton,smul_zero]
  refine ⟨P+a • K,by rw [linearImage_add,linearImage_smul_real,van,az,add_zero],?_⟩
  rw [mixedVolume_first_perturb _ _ _ ha]
  dsimp only [a]
  rw [div_mul_cancel₀ _ pos.ne']
  ring

/-- Adding a positive intrinsic segment that projects to zero balances any
pair without changing either projected body. -/
theorem balance_without_changing_projection (A : Fin m → Body (m+1)) (K P Q : Body (m+1))
    (L : Space (m+1) →ₗ[ℝ] Space t) (van : linearImage L K=0) (pos : 0 < mixedVolume (Fin.cons K A)) :
    ∃ M N : Body (m+1), linearImage L M=linearImage L P ∧ linearImage L N=linearImage L Q ∧
      mixedVolume (Fin.cons M A)=mixedVolume (Fin.cons N A) := by
  rcases le_total (mixedVolume (Fin.cons P A)) (mixedVolume (Fin.cons Q A)) with ord|ord
  · obtain ⟨M,mp,bal⟩ := correct_smaller_mean A K P Q L van pos ord
    exact ⟨M,Q,mp,rfl,bal⟩
  · obtain ⟨N,nq,bal⟩ := correct_smaller_mean A K Q P L van pos ord
    exact ⟨P,N,rfl,nq,bal.symm⟩

theorem adjust_critical_segment (A : Fin m → Body (m+1)) (crit : CriticalCollection A)
    (P Q : Body (m+1)) (L : Space (m+1) →ₗ[ℝ] Space t) (v : Space (m+1)) (nv : v ≠ 0) (kill : L v=0) :
    ∃ M N : Body (m+1), linearImage L M=linearImage L P ∧ linearImage L N=linearImage L Q ∧
      mixedVolume (Fin.cons M A)=mixedVolume (Fin.cons N A) := by
  apply balance_without_changing_projection A (segmentBody 0 v) P Q L
  · rw [linearImage_segment,map_zero,kill]
    exact SetLike.coe_injective (segment_same ℝ (0 : Space t))
  · exact (mixedVolume_pos_iff_essentialCollection _).mpr
      (essential_cons_of_critical _ crit _ (segment_direction_positive nv))

/-- Shifting either side by the nonnegative part of the proportionality
factor gives an equal-measure pair in the projected space. -/
theorem proportional_to_null_pair (A : Fin m → Body (m+2)) (X Y H : Body (m+2)) (a : ℝ)
    (proportional : ∀ T, afVolume T X A-afVolume T Y A=a*afVolume T H A) :
    ∃ P Q : Body (m+2), (mixedAreaMeasure (Fin.cons P A)).toMeasure=(mixedAreaMeasure (Fin.cons Q A)).toMeasure ∧
      ∀ x, h X x-h Y x=h P x-h Q x+a*h H x := by
  let p := max (-a) 0
  let q := max a 0
  have pn : 0 ≤ p := le_max_right .. 
  have qn : 0 ≤ q := le_max_right ..
  have diff : q-p=a := by
    rcases le_total a 0 with h|h <;> simp [p,q,h,neg_nonneg.mpr,neg_nonpos.mpr]
  refine ⟨X+p • H,Y+q • H,(area_eq_iff_pairings _ _ _).mpr (fun T => ?_),fun x => ?_⟩
  · rw [afVolume_comm T _,afVolume_comm T _,afVolume_perturb (mixedAreaMeasure_represents _) X H pn,
      afVolume_perturb (mixedAreaMeasure_represents _) Y H qn,afVolume_comm X T,afVolume_comm Y T,afVolume_comm H T]
    linear_combination (proportional T) - (afVolume T H A)*diff
  · rw [h_add,h_add,h_smul pn,h_smul qn]
    linear_combination (h H x)*diff

end AFEquality.SubspaceProduct
