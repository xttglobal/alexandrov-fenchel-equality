/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.IndependentGapPagesInterior
import AFEquality.IndependentGapPagesCrossing
import AFEquality.IndependentGapPagesNeighborhood

/-! The quantitative crossing in oblique coordinates and propagation
of a one-sided gap along the other ruling of the marked point. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Module RuledQuadric
open scoped Topology

/-- Intersection of the line through a proposed extreme with the
standing ribbon. The transverse coefficient is exactly zero. -/
theorem oblique_ribbon_crossing (B : Basis (Fin 3) ℝ (Space 3)) (x v w : Space 3)
    {r h t β : ℝ} (rp : 0<r) (hp : 0<h) (tp : 0<t) (tr : t≤r/2) (th : t≤h/4)
    (bb : |β|<r/4)
    (nearV : ∀ i, |B.coord i v-B.coord i (B 2)|<1/4)
    (nearW : ∀ i, |B.coord i w-B.coord i (B 0)|<1/4) :
    ∃ τ s z : ℝ, |τ|≤t/3 ∧ |s|<r/2 ∧ z∈Ioo 0 (h/2) ∧
      (x+β • B 1+t • v)+τ • w=x+s • B 1+z • B 2 := by
  have v0 : |B.coord 0 v|≤1/4 := by simpa [Basis.coord_apply,Basis.repr_self_apply] using (nearV 0).le
  have v1 : |B.coord 1 v|≤1/4 := by simpa [Basis.coord_apply,Basis.repr_self_apply] using (nearV 1).le
  have v2 : |B.coord 2 v-1|≤1/4 := by simpa [Basis.coord_apply,Basis.repr_self_apply] using (nearV 2).le
  have w0 : |B.coord 0 w-1|≤1/4 := by simpa [Basis.coord_apply,Basis.repr_self_apply] using (nearW 0).le
  have w1 : |B.coord 1 w|≤1/4 := by simpa [Basis.coord_apply,Basis.repr_self_apply] using (nearW 1).le
  have w2 : |B.coord 2 w|≤1/4 := by simpa [Basis.coord_apply,Basis.repr_self_apply] using (nearW 2).le
  let q := B.coord 0 v/B.coord 0 w
  have pp : 0<B.coord 0 w := by linarith [(abs_le.mp w0).1]
  have qb : |q|≤1/3 := by rw [abs_div,abs_of_pos pp,div_le_iff₀ pp]; linarith [(abs_le.mp w0).1]
  have err (i : Fin 3) (b : |B.coord i w|≤1/4) : |q*B.coord i w|≤1/12 := by
    rw [abs_mul]
    calc |q| * |B.coord i w| ≤ (1/3:ℝ)*(1/4) := mul_le_mul qb b (abs_nonneg _) (by norm_num)
         _ = _ := by norm_num
  let k (i : Fin 3) := B.coord i v-q*B.coord i w
  have l1 : |k 1|≤1/3 := (abs_sub _ _).trans (by linarith [err 1 w1])
  have l2 : 2/3≤k 2 ∧ k 2≤4/3 := by
    dsimp [k]
    have a := abs_le.mp v2
    have b := abs_le.mp (err 2 w2)
    constructor <;> linarith [a.1,a.2,b.1,b.2]
  refine ⟨-(t*q),β+t*k 1,t*k 2,?_,?_,?_,?_⟩
  · rw [abs_neg,abs_mul,abs_of_pos tp]
    linarith [mul_le_mul_of_nonneg_left qb tp.le]
  · apply (abs_add_le ..).trans_lt
    rw [abs_mul,abs_of_pos tp]
    linarith [mul_le_mul_of_nonneg_left l1 tp.le]
  · exact ⟨mul_pos tp (by linarith [l2.1]),by linarith [mul_le_mul_of_nonneg_left l2.2 tp.le]⟩
  · apply B.ext_elem
    intro i
    change B.coord i _=B.coord i _
    simp only [map_add,map_smul,smul_eq_mul,k]
    have cancel : t*q*(B.repr w 0)=t*(B.repr v 0) := by
      rw [mul_assoc,show q*(B.repr w 0)=B.repr v 0 from div_mul_cancel₀ _ pp.ne']
    fin_cases i <;> simp [Basis.coord_apply,Basis.repr_self_apply,Finsupp.single_apply,k] <;> linarith only [cancel]

set_option maxHeartbeats 800000 in
theorem GapNullBall.independent_gap_propagates {Ω F a R} (S : GapNullBall Ω F a R)
    {σ : Equiv.Perm (Fin 3)} {x : Space 3} (hx : x∈ball a R) (ex : extremeOn Ω F x)
    (A : IndependentRulingFrame Ω F σ x) {η : ℝ} (ep : 0<η)
    (gap : ∀ t∈Ioo (0:ℝ) η, ¬extremeOn Ω F (x+t • A.basis 2)) :
    ∃ δ>0, ∃ h>0, ∀ β : ℝ, |β|<δ → ∀ b : Space 3, b=x+β • A.basis 1 → extremeOn Ω F b →
      (LinearIndependent ℝ (A.facing b)) ∧ ∀ t∈Ioc (0:ℝ) h, ¬extremeOn Ω F (b+t • A.facing b 2) := by
  obtain ⟨ρ,pp,orient⟩ := A.neighborhood S hx ex
  let r := (R-dist x a)/4
  let H := min η r
  let D := min (r/4) (ρ/4)
  let h := min (H/4) (min D (r/2))
  have room : 0<R-dist x a := sub_pos.mpr hx
  have rp : 0<r := by dsimp [r]; positivity
  have Hp : 0<H := lt_min ep rp
  have Dp : 0<D := lt_min (by positivity) (by positivity)
  have hp : 0<h := lt_min (by positivity) (lt_min Dp (by positivity))
  have rsmall : r<R-dist x a := by dsimp [r]; linarith
  have d1 : D≤r/4 := min_le_left .. 
  have d2 : D≤ρ/4 := min_le_right ..
  have t1 : h≤H/4 := min_le_left ..
  have t2 : h≤D := (min_le_right ..).trans (min_le_left ..)
  have t3 : h≤r/2 := (min_le_right ..).trans (min_le_right ..)
  have clr : H<R-dist x a := (min_le_right ..).trans_lt rsmall
  have distStep (x : Space 3) (z : Space 3) (norm : ‖z‖=1) (s : ℝ) : dist (x+s • z) x=|s| := by simp [dist_eq_norm,norm_smul,norm]
  refine ⟨D,Dp,h,hp,?_⟩
  intro β bb b atB eb
  have xb : dist b x=|β| := atB ▸ distStep x _ (A.unit 1) β
  have bρ : b∈ball x ρ := mem_ball.mpr (xb ▸ (show |β|<ρ by linarith))
  obtain ⟨ib,vb⟩ := orient b bρ eb
  refine ⟨ib,?_⟩
  intro t ht ec
  let c := b+t • A.facing b 2
  have cb : dist c b=t := (distStep b _ (gapFacing_norm ..) t).trans (abs_of_pos ht.1)
  have cx := dist_triangle c b x
  rw [cb,xb] at cx
  have cρ : c∈ball x ρ := show dist c x<ρ by linarith [ht.2]
  obtain ⟨_,wc⟩ := orient c cρ ec
  have cdist : dist c a+t/3<R := by
    dsimp [r] at d1
    linarith [dist_triangle c x a,ht.2]
  have cball : c∈ball a R := show dist c a<R by linarith [ht.1]
  obtain ⟨τ,s,z,τb,sb,zb,hit⟩ := oblique_ribbon_crossing A.basis x (A.facing b 2) (A.facing c 0)
    rp Hp ht.1 (ht.2.trans t3) (ht.2.trans t1) (bb.trans_le d1) (vb 2) (wc 0)
  let y := x+s • A.basis 1+z • A.basis 2
  have cross : c+τ • A.facing c 0=y := by simpa only [c,y,atB] using hit
  have yz : gapRuling Ω (F (σ 1)) y=gapTangentPlane Ω F (σ 2) (σ 1) x := S.independent_gap_ribbon hx ex
    (σ.injective.ne (by decide)) (A.distinct S hx ex (by decide)) (A.unit 2) (A.flat 2) (A.unit 1) (A.flat 1)
    Hp rp clr rsmall (fun t ht => gap t ⟨ht.1,ht.2.trans_le (min_le_left ..)⟩) sb zb
  have onLine : y∈gapRuling Ω (F (σ 0)) c := by
    rw [← cross]
    apply AffineSubspace.mem_mk'.mpr
    simpa only [vsub_eq_sub,add_sub_cancel_left,IndependentRulingFrame.facing] using (gapFlatSpace Ω (F (σ 0)) c).smul_mem τ (gapFacing_mem (S.flat_chord cball ec _).1 _)
  have yroom : dist y c<R-dist c a := by
    rw [← cross,distStep c (A.facing c 0) (gapFacing_norm _ _) τ]
    linarith
  have dirEq := congrArg AffineSubspace.direction yz
  simp only [gapRuling,gapTangentPlane,AffineSubspace.direction_mk'] at dirEq
  have rank : finrank ℝ (gapFlatSpace Ω (F (σ 1)) y)=2 := by
    rw [dirEq]
    have z := Submodule.finrank_sup_add_finrank_inf_eq (gapFlatSpace Ω (F (σ 2)) x) (gapFlatSpace Ω (F (σ 1)) x)
    rw [(S.flat_chord hx ex _).1,(S.flat_chord hx ex _).1] at z
    exact (two_lines_fill_plane (S.flat_chord hx ex _).1 (S.flat_chord hx ex _).1
      (A.distinct S hx ex (by decide : (2:Fin 3)≠1)) (by omega) le_sup_left le_sup_right).2
  have plane := (S.ruling_in_partner_plane cball ec onLine yroom rank).2.2
  have le := AffineSubspace.direction_le plane
  simp only [gapRuling,AffineSubspace.direction_mk'] at le
  have belong := le (show A.facing c 0∈gapFlatSpace Ω (F (σ 0)) c from gapFacing_mem (S.flat_chord cball ec _).1 _)
  rw [dirEq] at belong
  have vanish (j : Fin 3) (nj : j≠0) : gapFlatSpace Ω (F (σ j)) x ≤ LinearMap.ker (A.basis.coord 0) := by
    have span : ℝ ∙ A.basis j=gapFlatSpace Ω (F (σ j)) x := Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem ..).mpr (A.flat j)) (by rw [finrank_span_singleton (A.basis.ne_zero j),(S.flat_chord hx ex _).1])
    rw [← span,Submodule.span_singleton_le_iff_mem,LinearMap.mem_ker]
    simp [Basis.coord_apply,Basis.repr_self_apply,nj]
  have vz := (sup_le (vanish 2 (by decide)) (vanish 1 (by decide))) belong
  have nonzero := wc 0 0
  rw [LinearMap.mem_ker] at vz
  rw [vz] at nonzero
  norm_num [Basis.coord_apply,Basis.repr_self_apply] at nonzero

end AFEquality.Parabolic

