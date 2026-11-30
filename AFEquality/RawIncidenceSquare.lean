/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapIntrinsicSquare

/-! The closed-square parametrization of the incidence grid. The odd ruling
through a point of the double stem cannot meet a second stem point.
This makes the whole square embedded at its original width. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module RuledQuadric
open scoped Topology

namespace ExtremeRulingGrid
variable {Ω : Set (Space 3)} {G : Fin 3 → Space 3 → ℝ} {r δ R : ℝ} {y : Space 3}

/-- The ambient formula also parametrizes every subrectangle without
changing the second parameter. -/
def point (P : ExtremeRulingGrid Ω G r δ y) (s t : ℝ) : Space 3 :=
  (y+s • P.base.val)+t • (P.odd s).val

def squareMap (P : ExtremeRulingGrid Ω G r δ y) (q : Icc (-δ) δ × Icc (-δ) δ) : Space 3 :=
  P.point q.1.val q.2.val

theorem squareMap_continuous (P : ExtremeRulingGrid Ω G r δ y) : Continuous P.squareMap := by
  have c : Continuous (fun s : Icc (-δ) δ => (P.odd s.val).val) :=
    continuous_subtype_val.comp (continuousOn_iff_continuous_restrict.mp P.odd_continuous)
  exact (continuous_const.add ((continuous_subtype_val.comp continuous_fst).smul continuous_const)).add
    ((continuous_subtype_val.comp continuous_snd).smul (c.comp continuous_fst))

private theorem unit_ne (v : Sphere 3) : v.val ≠ 0 := by
  intro e
  simpa [e] using mem_sphere_zero_iff_norm.mp v.property

private theorem span_of_unit {T : Submodule ℝ (Space 3)} (one : finrank ℝ T=1)
    {v : Sphere 3} (mem : v.val∈T) : ℝ ∙ v.val=T :=
  Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr mem)
    (by rw [one,finrank_span_singleton (unit_ne v)])

private theorem ruling_step {f : Space 3 → ℝ} {x : Space 3} {v : Sphere 3}
    (mem : v.val∈gapFlatSpace Ω f x) (t : ℝ) : x+t • v.val∈gapRuling Ω f x :=
  AffineSubspace.mem_mk'.mpr (by simpa using (gapFlatSpace Ω f x).smul_mem t mem)

private theorem room_of_inner_ball {x z : Space 3}
    (room : 3*r≤R) (hx : x∈ball (0 : Space 3) r) (hz : z∈ball (0 : Space 3) r) :
    dist z x<R-dist x 0 := by
  have d := dist_triangle z 0 x
  rw [dist_comm 0 x] at d
  linarith [mem_ball.mp hx,mem_ball.mp hz]

/-- On the complete closed square, the two parameters are uniquely
determined by the image point. -/
theorem point_eq_iff (P : ExtremeRulingGrid Ω G r δ y) (S : GapNullBall Ω G 0 R)
    (room : 3*r≤R) (width : 0≤δ) {s t s' t' : ℝ} (hs : s∈Icc (-δ) δ) (ht : t∈Icc (-δ) δ)
    (hs' : s'∈Icc (-δ) δ) (ht' : t'∈Icc (-δ) δ) :
    P.point s t=P.point s' t' ↔ s=s' ∧ t=t' := by
  constructor
  · intro collision
    let A (u : ℝ) := y+u • P.base.val
    have mid : (0:ℝ)∈Icc (-δ) δ := ⟨neg_nonpos.mpr width,width⟩
    have stem u (hu : u∈Icc (-δ) δ) : A u∈{x | extremeOn Ω G x}∩ball 0 r := by
      simpa [A] using P.extreme u hu 0 mid
    have base : y∈{x | extremeOn Ω G x}∩ball 0 r := by simpa [A] using stem 0 mid
    have rr : r≤R := by linarith [dist_nonneg (x := y) (y := 0),mem_ball.mp base.2]
    have odd_line (u v : ℝ) (hu : u∈Icc (-δ) δ) : P.point u v∈gapRuling Ω (G 0) (A u) :=
      ruling_step (P.odd_mem u hu) v
    have z := (P.extreme s hs t ht).2
    have same := S.same_kind_at_crossing ((ball_subset_ball rr) (stem s hs).2)
      ((ball_subset_ball rr) (stem s' hs').2) (stem s hs).1 (stem s' hs').1 0
      (odd_line s t hs) (collision.symm ▸ odd_line s' t' hs')
      (room_of_inner_ball room (stem s hs).2 z) (room_of_inner_ball room (stem s' hs').2 z)
    have seq : s=s' := by
      by_contra ne
      have other : A s'∈gapRuling Ω (G 0) (A s) := same.symm ▸ AffineSubspace.self_mem_mk' _ _
      have mem : (s'-s) • P.base.val∈gapFlatSpace Ω (G 0) (A s) := by
        have d := AffineSubspace.mem_mk'.mp other
        change A s'-A s∈_ at d
        rwa [show A s'-A s=(s'-s) • P.base.val by dsimp [A]; module] at d
      have eOdd := ((gapFlatSpace Ω (G 0) (A s)).smul_mem_iff (sub_ne_zero.mpr (Ne.symm ne))).mp mem
      obtain ⟨_,_,along⟩ := S.flat_chord ((ball_subset_ball rr) base.2) base.1 1
      have dbl := (along (A s) (ruling_step P.base_mem s) (room_of_inner_ball room base.2 (stem s hs).2)).1
      have eDbl : P.base.val∈gapFlatSpace Ω (G 1) (A s) := dbl.symm ▸ P.base_mem
      have rank j := (S.flat_chord ((ball_subset_ball rr) (stem s hs).2) (stem s hs).1 j).1
      have flat : gapFlatSpace Ω (G 1) (A s)=gapFlatSpace Ω (G 0) (A s) :=
        (span_of_unit (rank 1) eDbl).symm.trans (span_of_unit (rank 0) eOdd)
      have v : (P.double s 0).val∈gapFlatSpace Ω (G 1) (A s) := by
        simpa [A] using P.double_mem s hs 0 mid
      exact P.transverse s hs 0 mid ((span_of_unit (rank 0) (P.odd_mem s hs)).symm ▸ (flat ▸ v))
    subst s'
    exact ⟨rfl,smul_left_injective ℝ (unit_ne (P.odd s)) (add_left_cancel collision)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- The map on both closed parameter intervals is a closed embedding.
No shortening of either interval occurs in passing to the image. -/
theorem isClosedEmbedding (P : ExtremeRulingGrid Ω G r δ y) (S : GapNullBall Ω G 0 R)
    (room : 3*r≤R) (width : 0≤δ) : Topology.IsClosedEmbedding P.squareMap := by
  apply P.squareMap_continuous.isClosedEmbedding
  intro a b e
  obtain ⟨h,k⟩ := (P.point_eq_iff S room width a.1.property a.2.property b.1.property b.2.property).mp e
  exact Prod.ext (Subtype.ext h) (Subtype.ext k)

/-- The inverse on the embedded surface recovers both parameters
continuously. -/
def squareHomeomorph (P : ExtremeRulingGrid Ω G r δ y) (S : GapNullBall Ω G 0 R)
    (room : 3*r≤R) (width : 0≤δ) :
    (Icc (-δ) δ × Icc (-δ) δ) ≃ₜ range P.squareMap :=
  (P.isClosedEmbedding S room width).isEmbedding.toHomeomorph

/-- The two unit-speed strokes bound the Euclidean displacement without
any modulus of continuity for the rulings. -/
theorem squareMap_dist_le (P : ExtremeRulingGrid Ω G r δ y) (q : Icc (-δ) δ × Icc (-δ) δ) :
    dist (P.squareMap q) y≤2*δ := by
  have step (x : Space 3) (v : Sphere 3) (u : ℝ) : dist (x+u • v.val) x=|u| := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp v.property,mul_one]
  have h := dist_triangle (P.squareMap q) (y+q.1.val • P.base.val) y
  change dist (P.squareMap q) y ≤ dist ((y+q.1.val • P.base.val)+q.2.val • (P.odd q.1.val).val)
    (y+q.1.val • P.base.val) + dist (y+q.1.val • P.base.val) y at h
  rw [step,step] at h
  linarith [abs_le.mpr q.1.property,abs_le.mpr q.2.property]

end ExtremeRulingGrid

/-- The topological input for the incidence grid, on the normalized family.
Every supplied grid of the prescribed width is embedded. On the whole
square its double lines admit a joint continuous unit lift, with the
full third stroke still in the extreme set. The neighborhood works for
all nearby base points and all indicated widths. -/
theorem NormalizedEnvelope.embedded_incidence_sweep {Ω F R w r} (env : NormalizedEnvelope Ω F R w r)
    {b : Space 3} (bi : b∈ball (0 : Space 3) r) (level : height b=0)
    (gap : localRulingGapBound Ω (fun j => ballEnvelope 0 r (F j)) b) :
    let G := fun j => ballEnvelope 0 r (F j)
    ∃ ε : ℝ, 0<ε ∧ ∀ y∈ball b ε, ∀ δ∈Ioc 0 ε, ∀ P : ExtremeRulingGrid Ω G r δ y,
      Topology.IsClosedEmbedding P.squareMap ∧
      ∃ V : (Icc (-δ) δ × Icc (-δ) δ) → Sphere 3, Continuous V ∧
        ∀ q, ℝ ∙ (V q).val = ℝ ∙ (P.double q.1.val q.2.val).val ∧
          ∀ u∈Icc (-δ) δ, P.squareMap q+u • (V q).val∈{z | extremeOn Ω G z}∩ball 0 r := by
  let G := fun j => ballEnvelope 0 r (F j)
  obtain ⟨c,cp,_,orient⟩ := env.oriented_units_near bi level
  obtain ⟨a,ap,domain,lines⟩ := env.no_gaps_of_local_bound bi level gap
  let m := min a c
  let ε := m/4
  have mp : 0<m := lt_min ap cp
  have four : 4*ε=m := by dsimp [ε]; ring
  refine ⟨ε,by dsimp [ε]; positivity,?_⟩
  intro y hy δ hδ P
  have embed := P.isClosedEmbedding env.gap_null_ball env.centered.clearance.le hδ.1.le
  let U (z : Space 3) := orientedRulingUnit (gapFlatSpace Ω (G 1) z) 0
  let V (q : Icc (-δ) δ × Icc (-δ) δ) := U (P.squareMap q)
  have extreme (q : Icc (-δ) δ × Icc (-δ) δ) := P.extreme _ q.1.property _ q.2.property
  have close (q : Icc (-δ) δ × Icc (-δ) δ) : dist (P.squareMap q) b<3*ε :=
    (dist_triangle _ y b).trans_lt (by linarith [P.squareMap_dist_le q,mem_ball.mp hy,hδ.2])
  have lands (q : Icc (-δ) δ × Icc (-δ) δ) : P.squareMap q∈{z | extremeOn Ω G z}∩ball b c :=
    ⟨(extreme q).1,mem_ball.mpr (by linarith [close q,min_le_right a c,hδ.1,hδ.2])⟩
  have cv : Continuous V := ((orient 1).1.comp_continuous P.squareMap_continuous lands)
  refine ⟨embed,V,cv,?_⟩
  intro q
  have mem : (V q).val∈gapFlatSpace Ω (G 1) (P.squareMap q) := (orient 1).2 _ (lands q)
  have old := P.double_mem _ q.1.property _ q.2.property
  have rr : r≤R := by linarith [env.centered.clearance,env.centered.positive]
  have rank := (env.gap_null_ball.flat_chord ((ball_subset_ball rr) (extreme q).2) (extreme q).1 1).1
  refine ⟨(ExtremeRulingGrid.span_of_unit rank mem).trans (ExtremeRulingGrid.span_of_unit rank old).symm,?_⟩
  intro u hu
  have stroke : dist (P.squareMap q+u • (V q).val) (P.squareMap q)=|u| := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp (V q).property,mul_one]
  have xi : P.squareMap q∈ball b a := mem_ball.mpr (by linarith [close q,min_le_left a c,hδ.1,hδ.2])
  have zi : P.squareMap q+u • (V q).val∈ball b a := mem_ball.mpr
    ((dist_triangle _ (P.squareMap q) b).trans_lt (by linarith [stroke,abs_le.mpr hu,close q,hδ.2,min_le_left a c]))
  exact ⟨lines _ xi (extreme q).1 1 _ zi (ExtremeRulingGrid.ruling_step mem u),domain zi⟩

end AFEquality.Parabolic
