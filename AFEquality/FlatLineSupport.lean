/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.AnnularContacts
import AFEquality.OneDimensionalFlats

/-! Extension of a one-dimensional flat across a whole null chart ball,
with the entire chord in the ball-reference support. -/

noncomputable section
namespace AFEquality.Extrusion
open Set Metric MeasureTheory Parabolic
open scoped Topology RealInnerProductSpace

private theorem positive_annular_vertex {n : ℕ} {f : Space n → ℝ} (hf : ConvexOn ℝ univ f)
    (v : Sphere n) (line : symmetricFlatDirections f 0 ⊆ (ℝ ∙ v.val : Submodule ℝ (Space n)))
    {S : Set (Space n)} {r R : ℝ} (hr : 0 < r) (ann : S ⊆ closedBall 0 R \ ball 0 r)
    {p : Space n →L[ℝ] ℝ} (gen : (0 : Space n) ∈ convexHull ℝ (S ∩ contactSet univ f p)) :
    ∃ t ∈ Icc r R, t • v.val ∈ S ∩ contactSet univ f p := by
  classical
  obtain ⟨ι,hι,z,w,hz,_,pos,sum,bar⟩ := eq_pos_convex_span_of_mem_convexHull gen
  have mem (j : ι) : z j ∈ S ∩ contactSet univ f p := hz (mem_range_self j)
  have inside (j : ι) : z j ∈ (ℝ ∙ v.val : Submodule ℝ (Space n)) := line (by
    simpa only [sub_zero] using positive_contact_vertex_flat hf z (fun k => (mem k).2) w
      (fun k => (pos k).le) sum bar (pos j))
  choose t eq using fun j => Submodule.mem_span_singleton.mp (inside j)
  have unit := mem_sphere_zero_iff_norm.mp v.property
  have size (j) : ‖z j‖=|t j| := by rw [← eq j,norm_smul,unit,mul_one,Real.norm_eq_abs]
  have lo (j) : r ≤ |t j| := by
    rw [← size]
    exact le_of_not_gt (fun h => (ann (mem j).1).2 (mem_ball_zero_iff.mpr h))
  have hi (j) : |t j| ≤ R := by rw [← size]; exact mem_closedBall_zero_iff.mp (ann (mem j).1).1
  have some : ∃ j, 0 < t j := by
    by_contra! all
    haveI : Nonempty ι := by
      by_contra! empty
      letI : IsEmpty ι := empty
      simp at sum
    have neg (j) : t j < 0 := (all j).lt_of_ne (fun eq => by have l := lo j; rw [eq,abs_zero] at l; linarith)
    have realBar := congrArg (innerSL ℝ v.val) bar
    change (innerSL ℝ v.val) (∑ j, w j • z j) = (innerSL ℝ v.val) 0 at realBar
    simp only [map_sum,map_smul,map_zero,smul_eq_mul] at realBar
    have coord (j) : (innerSL ℝ v.val) (z j)=t j := by
      change ⟪v.val,z j⟫=t j
      rw [← eq j,real_inner_smul_right,inner_self_eq_one_of_norm_eq_one unit,mul_one]
    simp only [coord] at realBar
    exact (Finset.sum_neg (s := Finset.univ) (fun j _ => mul_neg_of_pos_of_neg (pos j) (neg j))
      Finset.univ_nonempty).ne realBar
  obtain ⟨j,hj⟩ := some
  refine ⟨t j,⟨?_,?_⟩,?_⟩
  · simpa only [abs_of_pos hj] using lo j
  · simpa only [abs_of_pos hj] using hi j
  · rw [eq j]
    exact mem j

theorem mixed_support_along_flat_ray {m : ℕ} (i : Fin (m+2)) (K : Body (m+2)) (C : Fin m → Body (m+2))
    (v : Sphere (m+1))
    (line : symmetricFlatDirections (chartFunction i K) 0 ⊆ (ℝ ∙ v.val : Submodule ℝ (Space (m+1))))
    {R : ℝ} (hR : 0 < R)
    (zero : (mixedAreaMeasure (Fin.cons K C)).toMeasure (gnomonic i '' ball 0 R)=0)
    (center : gnomonic i 0 ∈ (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support)
    {p : Space (m+1) →L[ℝ] ℝ} (hp : p ∈ subgradOn univ (chartFunction i K) 0) :
    ∀ t ∈ Ico (0:ℝ) R, gnomonic i (t • v.val) ∈ (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support ∧
      t • v.val ∈ contactSet univ (chartFunction i K) p := by
  let M := (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support
  let f := chartFunction i K
  have cf := continuousOn_univ.mp ((convexOn_chartFunction i K).continuousOn isOpen_univ)
  let Z := {s : ℝ | gnomonic i (s • v.val) ∈ M ∧ f (s • v.val)-p (s • v.val)=f 0-p 0}
  have path : Continuous (fun s : ℝ => s • v.val) := by fun_prop
  have closed : IsClosed Z := (Measure.isClosed_support.preimage ((continuous_gnomonic i).comp path)).inter
    (isClosed_eq ((cf.comp path).sub (p.continuous.comp path)) continuous_const)
  have hits (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b ≤ R) : ∃ s ∈ Icc a b, s ∈ Z := by
    have small := measure_mono_null (image_mono (ball_subset_ball (hab.le.trans hb))) zero
    have hull := mixed_contact_hull_on_annulus i K C ha hab small (mem_ball_self ha) center hp
    obtain ⟨s,hs,⟨_,hm⟩,hc⟩ := positive_annular_vertex (convexOn_chartFunction i K) v line ha
      (fun _ h => h.1) hull
    exact ⟨s,hs,hm,contact_intercept hc (show (0 : Space (m+1)) ∈ contactSet univ f p from ⟨trivial,hp⟩)⟩
  intro t ht
  have h : t ∈ Z := by
    rcases ht.1.eq_or_lt with eq | pos
    · subst t; simpa [Z] using center
    by_contra miss
    obtain ⟨δ,hd,near⟩ := Metric.isOpen_iff.mp closed.isOpen_compl t miss
    let b := min R (t+δ/2)
    have lt : t < b := lt_min ht.2 (by linarith)
    obtain ⟨s,hs,hz⟩ := hits t b pos lt (min_le_left ..)
    apply near (show s ∈ ball t δ by
      rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith only [hs.2,show b ≤ t+δ/2 from min_le_right ..,hd]) hz
  refine ⟨h.1,trivial,?_⟩
  intro y _
  have lo := hp y (mem_univ _)
  have eq := h.2
  change f (t • v.val)-p (t • v.val)=f 0-p 0 at eq
  change f (t • v.val)+p (y-t • v.val) ≤ f y
  change f 0+p (y-0) ≤ f y at lo
  rw [map_sub] at lo ⊢
  linarith

end AFEquality.Extrusion
