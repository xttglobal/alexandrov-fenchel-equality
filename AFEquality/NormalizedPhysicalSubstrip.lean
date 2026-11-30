/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledStripPhysicalTwist
import AFEquality.RuledStripExtraction
import AFEquality.NormalFormGridSections
import AFEquality.LocalLowerFromIncidence
import AFEquality.GapLengthRawApplication

/-! A local no-gap bound and empty interior of the extreme set
produce a split quadric with a fixed second width, in original coordinates. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter RuledQuadric
open scoped Topology

private theorem inner_grid_point {Ω G r δ y} (P : ExtremeRulingGrid Ω G r δ y)
    {b : Space 3} {ρ : ℝ} (near : y∈ball b (ρ/4)) (small : δ<ρ/4)
    {s t : ℝ} (si : s∈Icc (-δ) δ) (ti : t∈Icc (-δ) δ) : P.point s t∈ball b ρ := by
  have first : dist (y+s • P.base.val) y=|s| := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp P.base.property,mul_one]
  have second : dist (P.point s t) (y+s • P.base.val)=|t| := by
    rw [ExtremeRulingGrid.point,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      mem_sphere_zero_iff_norm.mp (P.odd s).property,mul_one]
  have top := dist_triangle (P.point s t) (y+s • P.base.val) b
  have mid := dist_triangle (y+s • P.base.val) y b
  rw [first] at mid
  rw [second] at top
  exact mem_ball.mpr (by linarith [abs_le.mpr si,abs_le.mpr ti,mem_ball.mp near,dist_nonneg (x:=y) (y:=b)])

theorem NormalizedEnvelope.local_quadric_of_gap_and_empty {Ω F R w r} (E : NormalizedEnvelope Ω F R w r)
    {b : Space 3} (bi : b∈ball (0 : Space 3) r) (level : height b=0)
    (gap : localRulingGapBound Ω (fun j => ballEnvelope 0 r (F j)) b)
    (empty : interior ({x | extremeOn Ω (fun j => ballEnvelope 0 r (F j)) x} ∩ ball 0 R)=∅) :
    localQuadricSubstrips Ω (fun j => ballEnvelope 0 r (F j)) r b := by
  let G := fun j => ballEnvelope 0 r (F j)
  obtain ⟨n,np,nr,noGap⟩ := E.no_gaps_of_local_bound bi level gap
  let U := ball b n
  have rr : r≤R := by linarith [E.centered.clearance,E.centered.positive]
  have uR : U⊆ball 0 R := nr.trans (ball_subset_ball rr)
  have eU : interior ({z | extremeOn Ω G z}∩U)=∅ := by
    apply eq_empty_of_subset_empty
    exact (interior_mono (inter_subset_inter Subset.rfl uR)).trans_eq empty
  refine ⟨n/4,by positivity,?_⟩
  intro y near ye off δ width P
  have allIn {s t : ℝ} (hs : s∈Icc (-δ) δ) (ht : t∈Icc (-δ) δ) : P.point s t∈U :=
    inner_grid_point P near width.2 hs ht
  apply P.quadricSubstrip_of_rectangle_segments E.gap_null_ball rr width.1
  · intro a b' c d ab cd left right
    exact P.rectangle_section E.gap_null_ball E.centered.clearance.le width.1.le isOpen_ball uR eU
      (fun x hx ex => noGap x hx ex 1) ab cd
      (left.trans Ioo_subset_Icc_self) (right.trans Ioo_subset_Icc_self)
      (fun s hs t ht => allIn (Ioo_subset_Icc_self (left hs)) (Ioo_subset_Icc_self (right ht)))
  · exact P.nonplanar_odd_lines E.gap_null_ball E.centered.clearance.le width.1

/-- All conclusions concerning a normalized envelope follow from the
gap-length and empty-interior assertions for its original triple. -/
theorem NormalizedEnvelope.impossible_of_gap_and_empty {Ω F R w r} (E : NormalizedEnvelope Ω F R w r)
    (gap : localRulingGapBound Ω (fun j => ballEnvelope 0 r (F j)) 0)
    (empty : interior ({x | extremeOn Ω (fun j => ballEnvelope 0 r (F j)) x} ∩ ball 0 R)=∅) : False := by
  have bi : (0 : Space 3) ∈ ball 0 r := mem_ball_self E.centered.positive
  have level : height (0 : Space 3)=0 := by simp [height]
  exact E.no_incidence_at_origin (E.incidence_of_local_quadric_substrips bi level gap
    (E.local_quadric_of_gap_and_empty bi level gap empty))

/-- The gap bound on the envelope is unconditional. Only the interior
of its original extreme set enters this contradiction. -/
theorem NormalizedEnvelope.impossible_of_empty {Ω F R w r} (E : NormalizedEnvelope Ω F R w r)
    (empty : interior ({x | extremeOn Ω (fun j => ballEnvelope 0 r (F j)) x} ∩ ball 0 R)=∅) : False :=
  E.impossible_of_gap_and_empty
    (E.local_gap_bound (mem_ball_self E.centered.positive) (by simp [height])) empty

end AFEquality.Parabolic
