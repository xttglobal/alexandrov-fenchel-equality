/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapIntrinsicSquare
import AFEquality.GapLengthRawApplication

/-! The extreme ruling grid in an unnormalized null ball. The coordinate
used to orient each line is chosen from that line at the marked point;
there is no pre-existing quadric. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module Filter RuledQuadric
open scoped Topology

private theorem span_unit {T : Submodule ℝ (Space 3)} (rank : finrank ℝ T=1)
    (v : Sphere 3) (mem : v.val∈T) : ℝ ∙ v.val=T := by
  have nz : v.val≠0 := by intro e; simpa [e] using mem_sphere_zero_iff_norm.mp v.property
  exact Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr mem)
    (by rw [rank,finrank_span_singleton nz])

/-- A continuous unit field on a neighborhood of any extreme, for one
given entry. Its hemisphere is determined intrinsically at the center. -/
theorem GapNullBall.local_unit_field {Ω F b R} (S : GapNullBall Ω F b R) (base : extremeOn Ω F b) (j : Fin 3) :
    ∃ (c : ℝ) (V : Space 3 → Sphere 3), 0<c ∧
      ContinuousOn V ({z | extremeOn Ω F z} ∩ ball b c) ∧ ∀ z∈ball b c, extremeOn Ω F z →
        (V z).val∈gapFlatSpace Ω (F j) z := by
  have bi := mem_ball_self S.positive (x:=b)
  let T := gapFlatSpace Ω (F j) b
  let v := gapUnit T
  have rank := (S.flat_chord bi base j).1
  have span : ℝ ∙ v.val=T := span_unit rank v (gapUnit_mem rank)
  have nz : v.val≠0 := by intro e; simpa [e] using mem_sphere_zero_iff_norm.mp v.property
  obtain ⟨k,nk⟩ : ∃ k : Fin 3, v.val k≠0 := by
    by_contra! all
    exact nz (by ext k; exact all k)
  have near := S.direction_continuity bi base j (isOpen_ne_fun
    ((PiLp.continuous_apply 2 _ k).comp continuous_subtype_val) continuous_const)
    (show ∀ u : Sphere 3, u.val∈T → u.val k≠0 from fun u hu => by
      obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp (span.symm ▸ hu)
      have ap : a≠0 := by
        rintro rfl
        have z : u.val=0 := by simpa using eq.symm
        simpa [z] using mem_sphere_zero_iff_norm.mp u.property
      rw [← eq,PiLp.smul_apply,smul_eq_mul]
      exact mul_ne_zero ap nk)
  obtain ⟨c,cp,loc⟩ := Metric.mem_nhds_iff.mp (near.and (isOpen_ball.mem_nhds bi))
  refine ⟨c,fun z => orientedRulingUnit (gapFlatSpace Ω (F j) z) k,cp,?_,?_⟩
  · intro z hz
    exact (S.oriented_unit_continuous (loc hz.2).2 hz.1 j k ((loc hz.2).1 hz.1)).mono inter_subset_left
  · intro z zi ze
    exact orientedRulingUnit_mem (S.flat_chord (loc zi).2 ze j).1 _

private theorem raw_ruling_step {Ω : Set (Space 3)} {f : Space 3 → ℝ} {z : Space 3} {v : Sphere 3}
    (mem : v.val∈gapFlatSpace Ω f z) (t : ℝ) : z+t • v.val∈gapRuling Ω f z :=
  AffineSubspace.mem_mk'.mpr (by simpa using (gapFlatSpace Ω f z).smul_mem t mem)

/-- The prescribed-parameter grid at the center of a saturated
ball. All the square points are extreme, including its boundary. -/
theorem GapNullBall.raw_center_grid {Ω F R} (S : GapNullBall Ω F 0 R) (base : extremeOn Ω F 0)
    {r : ℝ} (rp : 0<r) (room : 3*r≤R)
    (distinct : ∀ z∈ball (0 : Space 3) r, extremeOn Ω F z →
      gapFlatSpace Ω (F 0) z≠gapFlatSpace Ω (F 1) z)
    (nogap : ∀ z∈ball (0 : Space 3) r, extremeOn Ω F z → ∀ j y,
      y∈ball (0 : Space 3) r → y∈gapRuling Ω (F j) z → extremeOn Ω F y) :
    ∃ δ : ℝ, 0<δ ∧ 4*δ≤r ∧ Nonempty (ExtremeRulingGrid Ω F r δ 0) := by
  obtain ⟨a,U,ap,cu,hu⟩ := S.local_unit_field base 0
  obtain ⟨c,V,cp,cv,hv⟩ := S.local_unit_field base 1
  let δ := min a (min c r)/4
  have pos : 0<δ := div_pos (lt_min ap (lt_min cp rp)) (by norm_num)
  have da : 4*δ≤a := by dsimp [δ]; linarith [min_le_left a (min c r)]
  have dc : 4*δ≤c := by dsimp [δ]; linarith [(min_le_right a _).trans (min_le_left c r)]
  have dr : 4*δ≤r := by dsimp [δ]; linarith [(min_le_right a _).trans (min_le_right c r)]
  let e := V 0
  let A (s : ℝ) := (0 : Space 3)+s • e.val
  let D (s : ℝ) := U (A s)
  let B (s t : ℝ) := A s+t • (D s).val
  let I := Icc (-δ) δ
  have eflat : e.val∈gapFlatSpace Ω (F 1) 0 := hv 0 (mem_ball_self cp) base
  have ast s (si : s∈I) : dist (A s) 0≤δ := by
    simp only [A,zero_add,dist_zero_right,norm_smul,Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp e.property,mul_one]
    exact abs_le.mpr si
  have ai s (si : s∈I) : A s∈ball (0 : Space 3) r := (ast s si).trans_lt (by linarith)
  have ae s (si : s∈I) := nogap 0 (mem_ball_self rp) base 1 (A s) (ai s si) (raw_ruling_step eflat s)
  have odd s (si : s∈I) : (D s).val∈gapFlatSpace Ω (F 0) (A s) := hu _ ((ast s si).trans_lt (by linarith)) (ae s si)
  have bst s (si : s∈I) t (ti : t∈I) : dist (B s t) 0≤2*δ := by
    have step : dist (B s t) (A s)=|t| := by
      simp only [B,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp (D s).property,mul_one]
    linarith [dist_triangle (B s t) (A s) 0,ast s si,abs_le.mpr ti]
  have bi s (si : s∈I) t (ti : t∈I) : B s t∈ball (0 : Space 3) r := (bst s si t ti).trans_lt (by linarith)
  have be s (si : s∈I) t (ti : t∈I) := nogap _ (ai s si) (ae s si) 0 (B s t) (bi s si t ti) (raw_ruling_step (odd s si) t)
  have dbl s (si : s∈I) t (ti : t∈I) := hv _ ((bst s si t ti).trans_lt (by linarith)) (be s si t ti)
  have ca : Continuous A := by dsimp [A]; fun_prop
  have cb (s) : Continuous (B s) := by dsimp [B]; fun_prop
  refine ⟨δ,pos,dr,⟨⟨e,D,fun s t => V (B s t),eflat,odd,cu.comp ca.continuousOn
    (fun s si => ⟨ae s si,(ast s si).trans_lt (by linarith)⟩),
    fun s si t ti => ⟨be s si t ti,bi s si t ti⟩,dbl,fun s si => cv.comp (cb s).continuousOn
      (fun t ti => ⟨be s si t ti,(bst s si t ti).trans_lt (by linarith)⟩),?_⟩⟩⟩
  intro s si t ti along
  have rr : r≤R := by linarith
  have aR := (ball_subset_ball rr) (ai s si)
  have bR := (ball_subset_ball rr) (bi s si t ti)
  have near : dist (B s t) (A s)<R-dist (A s) 0 := by
    have tri := dist_triangle (B s t) 0 (A s)
    rw [dist_comm 0 (A s)] at tri
    linarith [mem_ball.mp (ai s si),mem_ball.mp (bi s si t ti)]
  have transported := ((S.flat_chord aR (ae s si) 0).2.choose_spec _ (raw_ruling_step (odd s si) t) near).1
  have atB : (D s).val∈gapFlatSpace Ω (F 0) (B s t) := transported.symm ▸ odd s si
  have common := (Submodule.span_singleton_le_iff_mem ..).mpr atB along
  have one j := (S.flat_chord bR (be s si t ti) j).1
  exact distinct _ (bi s si t ti) (be s si t ti)
    ((span_unit (one 0) (V (B s t)) common).symm.trans (span_unit (one 1) (V (B s t)) (dbl s si t ti)))

end AFEquality.Parabolic
