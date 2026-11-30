/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SegmentSupportCover
import AFEquality.UpperAreaComparison
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Continuity in the line direction lets an almost-everywhere trace
identity detect the polytopal mixed-area support of any distinguished slot. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory FacetMatrix FacetMatrix.SimpleFacetChart
open scoped NNReal Pointwise
variable {m n : ℕ}

theorem continuous_segment_from_origin : Continuous (fun x : Space n => segmentBody 0 x) := by
  have lip : LipschitzWith 1 (fun x : Space n => segmentBody 0 x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul]
    have near (a b : Space n) (z : Space n) (hz : z ∈ segmentBody 0 a) :
        ∃ w ∈ segmentBody 0 b, dist z w ≤ dist a b := by
      change z ∈ segment ℝ 0 a at hz
      rw [segment_eq_image] at hz
      obtain ⟨t,ht,rfl⟩ := hz
      refine ⟨t • b,?_,?_⟩
      · change t • b ∈ segment ℝ 0 b
        rw [segment_eq_image]
        exact ⟨t,ht,by simp⟩
      · simp only [smul_zero,zero_add,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    apply Metric.hausdorffDist_le_of_mem_dist dist_nonneg (near x y)
    intro z hz
    obtain ⟨w,hw,hd⟩ := near y x z hz
    exact ⟨w,hw,hd.trans_eq (dist_comm y x)⟩
  exact lip.continuous

theorem segment_translate_dilate (a u : Space n) (t : ℝ) :
    segmentBody a (a+t • u) = t • segmentBody 0 u + pointBody a := by
  let L := t • (LinearMap.id : Space n →ₗ[ℝ] Space n)
  have scale : (t • segmentBody 0 u : Body n) = segmentBody 0 (t • u) := by
    apply SetLike.coe_injective
    change L '' segment ℝ 0 u = segment ℝ 0 (t • u)
    simpa [L] using image_segment ℝ L.toAffineMap (0 : Space n) u
  rw [scale]
  apply SetLike.coe_injective
  change segment ℝ a (a+t • u) = segment ℝ 0 (t • u) + {a}
  rw [add_comm (segment ℝ 0 (t • u)) ({a} : Set (Space n)),Set.singleton_add]
  change segment ℝ a (a+t • u) = a +ᵥ segment ℝ 0 (t • u)
  rw [vadd_segment]
  simp

private theorem scaled_translated_area (D : Fin m → Body (m+3)) (P Z : Body (m+3))
    (p : Space (m+3)) (t : ℝ≥0) :
    quadraticArea D ((t:ℝ) • P + pointBody p) Z = t • quadraticArea D P Z := by
  let E : Fin (m+1) → Body (m+3) := Fin.cons Z D
  let M := fun X : Body (m+3) => (mixedAreaMeasure (Fin.cons X E)).toMeasure
  have area (X : Body (m+3)) : IsMixedAreaMeasure (Fin.cons X E) (M X) := mixedAreaMeasure_represents _
  letI : IsFiniteMeasure (M P) := (area P).1
  change M _ = t • M P
  apply (area _).unique
  refine ⟨inferInstance,fun K => ?_⟩
  rw [integral_smul_nnreal_measure,(area P).2 K]
  change (t:ℝ)*(((m+3:ℕ):ℝ)*afVolume K P E) = ((m+3:ℕ):ℝ)*afVolume K ((t:ℝ) • P+pointBody p) E
  rw [afVolume_translate_right,afVolume_comm K ((t:ℝ) • P),afVolume_comm K P]
  have zero : afVolume 0 K E = 0 := mixedVolume_point 0 0 rfl
  have sc := afVolume_perturb (area K) 0 P t.coe_nonneg
  rw [zero_add,zero,zero_add] at sc
  rw [sc]
  ring

def ambientUnit (S : Submodule ℝ (Space n)) (v : Metric.sphere (0 : S) 1) : Sphere n :=
  ⟨(v.val : Space n),mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp v.property)⟩

theorem segment_trace_from_ae (H : Body (m+3)) (D : Fin m → Body (m+3)) (pH : IsPolytope H)
    (pD : ∀ j, IsPolytope (D j)) (f : C(Sphere (m+3),ℝ))
    (ae : let S := (affineSpan ℝ (H : Set (Space (m+3)))).direction
      ∀ᵐ v : Metric.sphere (0:S) 1 ∂(volume : Measure S).toSphere,
        ∀ z ∈ (quadraticArea D (segmentBody 0 (ambientUnit S v).val) (ballBody _)).support, f z = 0) :
    ∀ z ∈ (quadraticArea D H (ballBody _)).support, f z = 0 := by
  let S := (affineSpan ℝ (H : Set (Space (m+3)))).direction
  let B := ballBody (m+3)
  let F := f^2
  let μ := fun v : Metric.sphere (0:S) 1 => mixedAreaMeasure
    (Fin.cons (segmentBody 0 (ambientUnit S v).val) (Fin.cons B D))
  have cont : Continuous (fun v => ∫ z, F z ∂(μ v)) := by
    apply (FiniteMeasure.continuous_integral_continuousMap F).comp
    apply (continuous_mixedArea_family _ mixedAreaMeasure_represents).comp
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun _ => continuous_const) j
    change Continuous (fun v : Metric.sphere (0:S) 1 => segmentBody 0 (v.val : Space (m+3)))
    exact continuous_segment_from_origin.comp (S.subtypeL.continuous.comp continuous_subtype_val)
  have all : ∀ v, ∫ z, F z ∂(μ v) = 0 := by
    apply congrFun (Measure.eq_of_ae_eq (μ := (volume : Measure S).toSphere) _ cont continuous_const)
    filter_upwards [ae] with v hv
    apply integral_eq_zero_of_ae
    filter_upwards [Measure.support_mem_ae (μ := (μ v).toMeasure)] with z hz
    change f z ^ 2 = 0
    simp [hv z hz]
  apply zero_on_ball_support_of_segments H D pH pD f
  intro a ha b hb z hz
  let d := b-a
  have inS : d ∈ S := by
    rw [show S = vectorSpan ℝ (H : Set (Space (m+3))) from direction_affineSpan ..]
    exact vsub_mem_vectorSpan ℝ (s := (H : Set (Space (m+3)))) hb ha
  by_cases dz : d = 0
  · have seg : segmentBody a b = (0:ℝ) • segmentBody 0 d + pointBody a := by
      have e : b = a := sub_eq_zero.mp dz
      simpa only [zero_smul,add_zero,e] using segment_translate_dilate a d 0
    have eq0 : quadraticArea D ((0:ℝ) • segmentBody 0 d + pointBody a) B = 0 :=
      (scaled_translated_area D (segmentBody 0 d) B a 0).trans (zero_smul ..)
    rw [seg,eq0] at hz
    exact (by simpa using hz : False).elim
  let v : Metric.sphere (0:S) 1 := ⟨⟨‖d‖⁻¹ • d,S.smul_mem _ inS⟩,
    mem_sphere_zero_iff_norm.mpr (by change ‖‖d‖⁻¹ • d‖ = 1
                                     rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr dz)),
                                       inv_mul_cancel₀ (norm_ne_zero_iff.mpr dz)])⟩
  have repr : b = a+‖d‖ • (ambientUnit S v).val := by
    change b = a+‖d‖ • ‖d‖⁻¹ • (b-a)
    rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr dz),one_smul,add_sub_cancel]
  have seg := (congrArg (segmentBody a) repr).trans (segment_translate_dilate a (ambientUnit S v).val ‖d‖)
  have on : ∫ z, F z ∂(quadraticArea D (segmentBody a b) B) = 0 := by
    have scaled := scaled_translated_area D (segmentBody 0 (ambientUnit S v).val) B a ‖d‖₊
    change quadraticArea D (‖d‖ • segmentBody 0 (ambientUnit S v).val + pointBody a) B = _ at scaled
    rw [seg,scaled,integral_smul_nnreal_measure]
    change (‖d‖₊:ℝ)* (∫ z, F z ∂(μ v)) = 0
    rw [all,mul_zero]
  letI : IsFiniteMeasure (quadraticArea D (segmentBody a b) B) := (mixedAreaMeasure_represents _).1
  have val := (integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg (f y))
    (F.continuous.integrable_of_hasCompactSupport (μ := quadraticArea D (segmentBody a b) B) (HasCompactSupport.of_compactSpace _))).mp on
  have vz : F z = 0 := Measure.support_subset_of_isClosed (isClosed_eq F.continuous continuous_const) val hz
  exact sq_eq_zero_iff.mp vz

end AFEquality
