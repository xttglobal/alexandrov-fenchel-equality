/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawStrip
import AFEquality.RuledEnvelopeSimplex

/-! The one-ended partner ribbon. A nonextreme open
half-chord and the partner ruling at its extreme endpoint determine
one supporting contact and the flat plane throughout the ribbon. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Module RuledQuadric
open scoped Topology

private theorem contact_flat_space {Ω : Set (Space 3)} {f : Space 3 → ℝ} (cf : ConvexOn ℝ Ω f)
    {p : Space 3 →L[ℝ] ℝ} {x : Space 3} (cx : x∈contactSet Ω f p) :
    gapFlatSpace Ω f x = lineGerms (contactSet Ω f p) (convex_contactSet cf p) x cx := by
  rw [gapFlatSpace,flatDirectionsOn_eq_lineGerms cf cx.1 cx.2,Submodule.span_eq]

/-- The natural partner plane controls every point of the convex hull
of the partner's edge with the tip, including points off the base ruling. -/
theorem GapNullBall.independent_gap_contact {Ω F a R} (S : GapNullBall Ω F a R)
    {x : Space 3} (hx : x∈ball a R) (ex : extremeOn Ω F x) {j k : Fin 3} (jk : j≠k)
    (diff : gapFlatSpace Ω (F j) x≠gapFlatSpace Ω (F k) x) {v : Space 3}
    (unit : ‖v‖=1) (dir : v∈gapFlatSpace Ω (F j) x) {h r : ℝ} (hp : 0<h)
    (clear : h<R-dist x a) (room : r<R-dist x a)
    (gap : ∀ t∈Ioo (0:ℝ) h, ¬extremeOn Ω F (x+t • v)) :
    let H := convexHull ℝ (insert (x+h • v) (gapEdge Ω (F k) x r))
    let T := (gapTangentPlane Ω F j k x).direction
    finrank ℝ T=2 ∧ ∃ p : Space 3 →L[ℝ] ℝ, H⊆contactSet Ω (F k) p ∧
      ∀ y∈H, gapFlatSpace Ω (F k) y ≤ T := by
  intro H T
  let d := (h/2) • v
  let m := x+d
  have left : m-d=x := add_sub_cancel_right .. 
  have right : m+d=x+h • v := by dsimp [m,d]; module
  have re (t : ℝ) : m+t • d=x+((t+1)*(h/2)) • v := by dsimp [m,d]; module
  have scale (t) (ht : t∈Icc (-1:ℝ) 1) : (t+1)*(h/2)∈Icc (0:ℝ) h := by
    constructor <;> nlinarith [ht.1,ht.2,mul_nonneg (show 0≤t+1 by linarith [ht.1]) hp.le,
      mul_nonneg (show 0≤1-t by linarith [ht.2]) hp.le]
  have near (t) (ht : t∈Icc (-1:ℝ) 1) : dist (m+t • d) x < R-dist x a := by
    rw [re,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (scale t ht).1,unit,mul_one]
    exact (scale t ht).2.trans_lt clear
  have inBall (t) (ht : t∈Icc (-1:ℝ) 1) : m+t • d∈ball a R := (dist_triangle _ x a).trans_lt (by linarith [near t ht])
  have onLine (t : ℝ) : m+t • d∈gapRuling Ω (F j) x := by
    apply AffineSubspace.mem_mk'.mpr
    change (m+t • d)-x∈_
    rw [re,add_sub_cancel_left]
    exact (gapFlatSpace Ω (F j) x).smul_mem _ dir
  have hd : d∈gapFlatSpace Ω (F j) x := (gapFlatSpace Ω (F j) x).smul_mem _ dir
  obtain ⟨p,pl,pr,dm,low,_⟩ := gap_contact_across S.open_domain (S.convex k) m d
    (fun t ht => S.contains (ball_subset_closedBall (inBall t ht))) (fun t ht =>
      S.nonextreme_on_chord hx ex j (onLine t) (near t (Ioo_subset_Icc_self ht)) (re t ▸ gap _ ⟨by
        exact mul_pos (by linarith [ht.1]) (half_pos hp),by nlinarith [mul_pos (sub_pos.mpr ht.2) hp]⟩) k hd)
  rw [left] at pl low
  rw [right] at pr
  have nz : d≠0 := smul_ne_zero (half_pos hp).ne' (norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero))
  have one := (S.flat_chord hx ex j).1
  have gen : ℝ ∙ d=gapFlatSpace Ω (F j) x := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem ..).mpr hd) (by rw [one,finrank_span_singleton nz])
  have mid : m∈gapRuling Ω (F j) x := by simpa using onLine 0
  have inside : dist m x<R-dist x a := by simpa using near 0 (by constructor <;> norm_num)
  have cap := ((S.flat_chord hx ex j).2.choose_spec _ mid inside).2.2 k jk.symm
  have dims := two_lines_fill_plane one (S.flat_chord hx ex k).1 diff cap
    (gen ▸ (Submodule.span_singleton_le_iff_mem ..).mpr dm) low
  have eq : T=gapFlatSpace Ω (F k) m := by simpa only [T,gapTangentPlane,AffineSubspace.direction_mk'] using dims.1
  have contact : H⊆contactSet Ω (F k) p := by
    apply convexHull_min _ (convex_contactSet (S.convex k) p)
    rintro y (hy|hy)
    · exact hy ▸ pr
    · exact S.ruling_contact hx ex k pl hy.1 ((mem_closedBall.mp hy.2).trans_lt room)
  have plane : H⊆gapTangentPlane Ω F j k x := by
    apply convexHull_min _ (gapTangentPlane Ω F j k x).convex
    rintro y (hy|hy)
    · rw [hy]
      exact AffineSubspace.mem_mk'.mpr (by simpa using
        (show h • v∈gapFlatSpace Ω (F j) x ⊔ gapFlatSpace Ω (F k) x from (show gapFlatSpace Ω (F j) x ≤ _ from le_sup_left) ((gapFlatSpace Ω (F j) x).smul_mem h dir)))
    · exact (AffineSubspace.mk'_le_mk'_iff x).mpr (show gapFlatSpace Ω (F k) x ≤ _ from le_sup_right) hy.1
  have cm : m∈contactSet Ω (F k) p := by
    have midmem := (convex_contactSet (S.convex k) p) pl pr (by norm_num : 0≤(1/2:ℝ)) (by norm_num : 0≤(1/2:ℝ)) (by norm_num)
    have center : (1/2:ℝ) • x + (1/2:ℝ) • (x+h • v)=m := by dsimp [m,d]; module
    exact center ▸ midmem
  have mp : m∈gapTangentPlane Ω F j k x := (AffineSubspace.mk'_le_mk'_iff x).mpr
    (show gapFlatSpace Ω (F j) x ≤ _ from le_sup_left) mid
  refine ⟨by rw [eq]; exact dims.2,p,contact,?_⟩
  intro y yh
  have face : y∈flatFace _ (convex_contactSet (S.convex k) p) m cm :=
    ⟨contact yh,contact_flat_space (S.convex k) cm ▸ eq ▸ AffineSubspace.vsub_mem_direction (plane yh) mp⟩
  rw [eq,contact_flat_space (S.convex k) (contact yh),contact_flat_space (S.convex k) cm]
  exact lineGerms_le_of_mem_flatFace _ cm face

end AFEquality.Parabolic

