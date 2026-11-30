/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SupercriticalSegmentPairs
import AFEquality.SegmentSupportCover

noncomputable section
namespace AFEquality
open Set MeasureTheory FacetMatrix FacetMatrix.SimpleFacetChart
open scoped RealInnerProductSpace
variable {m n : ℕ}

theorem support_segment_orthogonal (z : Sphere n) (d : Space n) (orth : ⟪z.val,d⟫ = 0) :
    sphereSupport (segmentBody 0 d) z = 0 := by
  let L := innerSL ℝ z.val
  let B := segmentBody 0 d
  change support B L = 0
  have sub : (B : Set (Space n)) ⊆ (L.ker : Set (Space n)) :=
    L.ker.convex.segment_subset L.ker.zero_mem (LinearMap.mem_ker.mpr orth)
  exact le_antisymm ((support_le B L).mpr fun x hx => (LinearMap.mem_ker.mp (sub hx)).le)
    (by simpa only [map_zero] using le_support B L (left_mem_segment ℝ 0 d))

/-- Two local translations differ only in the plane of their slicing lines.
Testing that difference itself as a third segment proves the assertion. -/
theorem equatorial_translations_compatible (D : Fin m → Body (m+3)) (f : C(Sphere (m+3),ℝ))
    (v u : Sphere (m+3)) (sc : SupercriticalCollection (fun j => linearImage (tangentCoordinates v) (D j)))
    (ind : u.val ∉ ℝ ∙ v.val) (a b : Space (m+3))
    (va : ∀ z ∈ (quadraticArea D (segmentBody 0 v.val) (ballBody _)).support, f z = ⟪z.val,a⟫)
    (ub : ∀ z ∈ (quadraticArea D (segmentBody 0 u.val) (ballBody _)).support, f z = ⟪z.val,b⟫) :
    a-b ∈ (ℝ ∙ v.val) ⊔ (ℝ ∙ u.val) := by
  by_contra out
  let V := segmentBody 0 v.val
  let U := segmentBody 0 u.val
  let T := segmentBody 0 (a-b)
  let μ := quadraticArea D V U
  have vanish : ∫ z, sphereSupport T z ∂μ = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Measure.support_mem_ae (μ := μ)] with z hz
    have av := va z (quadraticArea_support_subset_ball D V U hz)
    have hu : z ∈ (quadraticArea D U V).support := quadraticArea_comm D V U ▸ hz
    have bv := ub z (quadraticArea_support_subset_ball D U V hu)
    apply support_segment_orthogonal
    rw [inner_sub_right,← av,← bv,sub_self]
  have value := (mixedAreaMeasure_represents (Fin.cons V (Fin.cons U D))).2 T
  change ∫ z, sphereSupport T z ∂μ = ((m+3:ℕ):ℝ)*afVolume T V (Fin.cons U D) at value
  rw [vanish,swap_first_third T V U,afVolume_comm U V] at value
  exact (mul_pos (by positivity : 0 < ((m+3:ℕ):ℝ)) (three_segment_positive D v sc u.val (a-b) ind out)).ne value

private theorem two_coefficients (u v d : Space n) (h : d ∈ (ℝ ∙ u) ⊔ (ℝ ∙ v)) :
    ∃ a b : ℝ, d = a • u+b • v := by
  obtain ⟨x,hx,y,hy,eq⟩ := Submodule.mem_sup.mp h
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hy
  exact ⟨a,b,eq.symm⟩

/-- Three mutually compatible normal-line translations have a common
representative as soon as the third direction is transverse to the plane
of the first two. The representative depends only on those first two. -/
theorem glue_normal_lines (v w sv sw : Space n) (ind : v ∉ ℝ ∙ w)
    (compat : sv-sw ∈ (ℝ ∙ v) ⊔ (ℝ ∙ w)) :
    ∃ s : Space n, ∀ (u su : Space n), u ∉ (ℝ ∙ v) ⊔ (ℝ ∙ w) →
      su-sv ∈ (ℝ ∙ u) ⊔ (ℝ ∙ v) → su-sw ∈ (ℝ ∙ u) ⊔ (ℝ ∙ w) → su-s ∈ ℝ ∙ u := by
  obtain ⟨a,b,ab⟩ := two_coefficients v w _ compat
  refine ⟨sv-a • v,?_⟩
  intro u su out uv uw
  obtain ⟨c,d,cd⟩ := two_coefficients u v _ uv
  obtain ⟨e,f,ef⟩ := two_coefficients u w _ uw
  have cycle : (c-e) • u = (-(d+a)) • v + (f-b) • w := by
    linear_combination (norm := module) -cd+ef-ab
  have same : c = e := by
    by_contra ne
    apply out
    apply (Submodule.smul_mem_iff _ (sub_ne_zero.mpr ne)).mp
    rw [cycle]
    exact Submodule.mem_sup.mpr ⟨_,Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v),
      _,Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w),rfl⟩
  rw [same,sub_self,zero_smul] at cycle
  have fix : d+a = 0 := by
    by_contra ne
    apply ind
    apply (Submodule.smul_mem_iff _ ne).mp
    have eq : (d+a) • v = (f-b) • w := by linear_combination (norm := module) cycle
    exact eq ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)
  apply Submodule.mem_span_singleton.mpr
  refine ⟨c,?_⟩
  have correction : (d+a) • v = 0 := by rw [fix,zero_smul]
  linear_combination (norm := module) -cd-correction

end AFEquality
