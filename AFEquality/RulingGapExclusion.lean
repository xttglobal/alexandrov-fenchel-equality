/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapSegments
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.LocallyConstant.Basic

/-! Passage from relatively open gaps on flat lines to the compact
separation of non-extreme segments. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric
open scoped Topology

/-- Affine germs on an interval have a common slope and intercept. -/
theorem affine_on_preconnected_of_local {f : ℝ → ℝ} {S : Set ℝ} (pre : IsPreconnected S)
    (loc : ∀ t ∈ S, ∃ a b : ℝ, f =ᶠ[𝓝 t] (fun u => a*u+b)) :
    ∃ a b : ℝ, ∀ t ∈ S, f t = a*t+b := by
  rcases S.eq_empty_or_nonempty with rfl | some
  · exact ⟨0,0,fun _ h => h.elim⟩
  let coeff (t : S) := (deriv f t.val,f t.val - deriv f t.val*t.val)
  have near : IsLocallyConstant coeff := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    obtain ⟨a,b,agree⟩ := loc t.val t.property
    have aux : ∀ᶠ u in 𝓝 t.val, (deriv f u,f u-deriv f u*u) = (a,b) := by
      filter_upwards [agree,agree.deriv] with u hu hd
      have deriv_eq : deriv f u = a := by simpa only [deriv_add_const,deriv_const_mul_id] using hd
      rw [deriv_eq,hu]
      congr 1 <;> ring
    have pull := continuous_subtype_val.continuousAt.tendsto (x := t) aux
    filter_upwards [pull] with u hu
    exact hu.trans aux.self_of_nhds.symm
  let t₀ : S := ⟨some.choose,some.choose_spec⟩
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp pre
  refine ⟨(coeff t₀).1,(coeff t₀).2,fun t ht => ?_⟩
  have pair := (IsLocallyConstant.iff_is_const.mp near) (⟨t,ht⟩ : S) t₀
  have a : deriv f t=(coeff t₀).1 := congrArg Prod.fst pair
  have b : f t-deriv f t*t=(coeff t₀).2 := congrArg Prod.snd pair
  rw [a] at b
  linarith

theorem affine_on_interval_of_local {f : ℝ → ℝ} {l h : ℝ} (_order : l ≤ h)
    (loc : ∀ t ∈ Icc l h, ∃ a b : ℝ, f =ᶠ[𝓝 t] (fun u => a*u+b)) :
    ∃ a b : ℝ, ∀ t ∈ Icc l h, f t = a*t+b := affine_on_preconnected_of_local isPreconnected_Icc loc

/-- A ball with three radii of clearance lies in every
interior point's natural domain ball, including the entire closed chord. -/
theorem closed_ball_in_domain_ball {a y : Space 3} {R r : ℝ}
    (room : 3*r < R-‖a‖) (inside : y ∈ ball a r) :
    closedBall a r ⊆ ball y (R-‖y‖) := by
  intro x hx
  have xy := dist_triangle x a y
  have ya := mem_ball.mp inside
  have ax := mem_closedBall.mp hx
  have yn := norm_le_norm_add_norm_sub' y a
  rw [← dist_eq_norm] at yn
  rw [dist_comm a y] at xy
  apply mem_ball.mpr
  linarith

private theorem distance_step (x : Space 3) (v : Sphere 3) (s : ℝ) : dist (x+s • v.val) x = |s| := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp v.property,mul_one]

/-- The compact separation of non-extreme segments, in affine-line
coordinates. The third argument after the length describes the local
affine germs on a non-extreme segment given by the line alternative. The
first is the single entry affine on the full chord. The meeting point is
coordinate zero, and either end of the segment may furnish its long
side. -/
theorem long_nonextreme_segments_away {C N K : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ}
    (hc : IsClosed C) (inc : N ⊆ C) (op : IsOpen N) (cont : ∀ i, ContinuousOn (F i) C)
    (compact : IsCompact K) (piece : ∀ x ∈ K, x ∈ N ∧ height x = 0)
    (rule : ∀ i z, z ∈ N → height z = 0 → ∀ v ∈ flatDirectionsOn C (F i) z, graphRulingDirection i z v)
    (η : ℝ) (positive : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ thickening ρ K, ∀ (v : Sphere 3) (i : Fin 3) (l h : ℝ),
      l ≤ 0 → 0 ≤ h → η ≤ h-l →
      (∃ a b : ℝ, ∀ t, x+t • v.val ∈ N → F i (x+t • v.val) = a*t+b) →
      (∀ j t, t ∈ Icc l h → ∃ a b : ℝ, (fun z : ℝ => F j (x+z • v.val)) =ᶠ[𝓝 t] (fun z => a*z+b)) → False := by
  obtain ⟨d,hd,protect⟩ := compact.exists_thickening_subset_open op (fun x hx => (piece x hx).1)
  let δ := min (η/2) (d/4)
  have pos : 0 < δ := lt_min (half_pos positive) (by positivity)
  have scale : δ ≤ d/4 := min_le_right _ _
  have len : δ ≤ η/2 := min_le_left _ _
  have buffer (x) (xk : x ∈ K) : closedBall x (δ/2) ⊆ N := by
    intro z hz
    exact protect (mem_thickening_iff.mpr ⟨x,xk,(mem_closedBall.mp hz).trans_lt (by linarith)⟩)
  obtain ⟨ρ,posρ,excluded⟩ := compact_piece_avoids_longSegmentCenters hc cont compact piece rule pos buffer
  refine ⟨min ρ (d/4),lt_min posρ (by positivity),?_⟩
  intro x near v i l h lo hi long chord germs
  obtain ⟨b,bk,reach⟩ := mem_thickening_iff.mp near
  have xr : x ∈ thickening ρ K := mem_thickening_iff.mpr ⟨b,bk,reach.trans_le (min_le_left _ _)⟩
  have xd : dist x b < d/4 := reach.trans_le (min_le_right _ _)
  have inside (s : ℝ) (small : |s| ≤ δ) : x+s • v.val ∈ N := by
    apply protect
    apply mem_thickening_iff.mpr
    refine ⟨b,bk,(dist_triangle _ x b).trans_lt ?_⟩
    rw [distance_step]
    linarith
  obtain ⟨a,b',line⟩ := chord
  choose A B shared using fun j => affine_on_interval_of_local (lo.trans hi) (germs j)
  have chooseSide : δ ≤ h ∨ l ≤ -δ := by by_cases f : δ ≤ h; exact Or.inl f; exact Or.inr (by linarith)
  obtain ⟨e,esgn,insideJ⟩ : ∃ e : ℝ, (e=1 ∨ e= -1) ∧ e*δ ∈ Icc l h := by
    rcases chooseSide with h | h'
    · exact ⟨1,Or.inl rfl,by simpa using (show δ ∈ Icc l _ from ⟨by linarith,h⟩)⟩
    · exact ⟨-1,Or.inr rfl,by simpa using (show -δ ∈ Icc _ _ from ⟨h',by linarith⟩)⟩
  have absE : |e|=1 := by rcases esgn with rfl | rfl <;> norm_num
  let w : Sphere 3 := ⟨e • v.val,mem_sphere_zero_iff_norm.mpr (by rw [norm_smul,Real.norm_eq_abs,absE,mem_sphere_zero_iff_norm.mp v.property,one_mul])⟩
  have path (t : ℝ) : t • w.val = (e*t) • v.val := by dsimp [w]; rw [smul_smul,mul_comm]
  have atStep (t : ℝ) (atT : |t| ≤ δ) : x+t • w.val ∈ N := by
    rw [path]
    exact inside _ (by simpa only [abs_mul,absE,one_mul] using atT)
  have xN : x ∈ N := by simpa using atStep 0 (by simpa using pos.le)
  have plus := atStep δ (by rw [abs_of_pos pos])
  have neg := atStep (-δ) (by rw [abs_neg,abs_of_pos pos])
  have mid := atStep (δ/2) (by rw [abs_of_pos (half_pos pos)]; linarith)
  have minus : x-δ • w.val ∈ N := by simpa only [neg_smul,← sub_eq_add_neg] using neg
  apply excluded x xr i
  refine ⟨w,⟨inc xN,inc minus,inc plus,inc mid⟩,?_,?_⟩
  · have fp := plus
    rw [path] at fp
    rw [path] at neg
    have f₀ := line 0 (by simpa using xN)
    simp only [zero_smul,add_zero,mul_zero,zero_add] at f₀
    rw [sub_eq_add_neg,← neg_smul,path,path,line _ fp,line _ neg,f₀]
    ring
  · intro j
    have f₀ := shared j 0 ⟨lo,hi⟩
    simp only [zero_smul,add_zero,mul_zero,zero_add] at f₀
    have hm : e*(δ/2) ∈ Icc l h := ⟨by nlinarith [insideJ.1],by nlinarith [insideJ.2]⟩
    rw [path,path,shared _ _ insideJ,shared _ _ hm,f₀]
    ring

end AFEquality.Parabolic
