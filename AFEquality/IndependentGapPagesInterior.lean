/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.IndependentGapPagesRibbon

/-! Flats on the rectangular interior portion of a partner triangle. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Module RuledQuadric
open scoped Topology

private theorem in_triangle {x u v : Space 3} {h r : ℝ} (hp : 0<h) (rp : 0<r)
    {Ω : Set (Space 3)} {f : Space 3 → ℝ} (unit : ‖u‖=1) (dir : u∈gapFlatSpace Ω f x)
    {s t : ℝ} (hs : |s|<r/2) (ht : t∈Ioo 0 (h/2)) :
    x+s • u+t • v∈convexHull ℝ (insert (x+h • v) (gapEdge Ω f x r)) := by
  let l := t/h
  have lp : 0<l := div_pos ht.1 hp
  have lh : l<1/2 := (div_lt_iff₀ hp).mpr (by linarith [ht.2])
  have ep : 0<1-l := by linarith
  let q := s/(1-l)
  have qb : |q|≤r := by
    rw [abs_div,abs_of_pos ep,div_le_iff₀ ep]
    nlinarith only [hs.le,mul_le_mul_of_nonneg_left lh.le rp.le]
  let C := convexHull ℝ (insert (x+h • v) (gapEdge Ω f x r))
  have base : x+q • u∈C := subset_convexHull ℝ _ (Or.inr ⟨AffineSubspace.mem_mk'.mpr (by
    simpa using (gapFlatSpace Ω f x).smul_mem q dir),by simpa [mem_closedBall,dist_eq_norm,norm_smul,unit] using qb⟩)
  have tip : x+h • v∈C := subset_convexHull ℝ _ (Or.inl rfl)
  have combo := convex_convexHull ℝ _ base tip ep.le lp.le (sub_add_cancel 1 l)
  have b : (1-l)*q=s := by dsimp [q]; field_simp
  have c : l*h=t := div_mul_cancel₀ _ hp.ne'
  have eq : (1-l) • (x+q • u)+l • (x+h • v)=x+s • u+t • v := by
    rw [smul_add,smul_add,smul_smul,smul_smul,b,c,sub_smul,one_smul]; abel
  exact eq ▸ combo

theorem gap_flat_of_contact_neighborhood {Ω : Set (Space 3)} {f : Space 3 → ℝ} (cf : ConvexOn ℝ Ω f)
    {p : Space 3 →L[ℝ] ℝ} {y v : Space 3} (cy : y∈contactSet Ω f p)
    (near : ∀ᶠ t : ℝ in 𝓝 0, y+t • v∈contactSet Ω f p) : v∈gapFlatSpace Ω f y := by
  obtain ⟨ε,ep,fit⟩ := Metric.mem_nhds_iff.mp near
  let d := ε/2
  have pos : 0<d := half_pos ep
  have small : d<ε := half_lt_self ep
  apply Submodule.subset_span
  rw [flatDirectionsOn_eq_lineGerms cf cy.1 cy.2]
  apply (mem_lineGerms_iff _ _ _ cy v).mpr
  exact ⟨d,pos,fit (by simpa [mem_ball,Real.dist_eq,abs_of_pos pos] using small),
    by simpa [neg_smul,sub_eq_add_neg] using fit (show -d∈ball 0 ε by simpa [Real.dist_eq,abs_of_pos pos] using small)⟩

/-- Every point of this open rectangle inside the one-ended triangle
has exactly the partner plane as its affine flat. -/
theorem GapNullBall.independent_gap_ribbon {Ω F a R} (S : GapNullBall Ω F a R)
    {x : Space 3} (hx : x∈ball a R) (ex : extremeOn Ω F x) {j k : Fin 3} (jk : j≠k)
    (diff : gapFlatSpace Ω (F j) x≠gapFlatSpace Ω (F k) x) {u v : Space 3}
    (vu : ‖v‖=1) (vd : v∈gapFlatSpace Ω (F j) x) (uu : ‖u‖=1) (ud : u∈gapFlatSpace Ω (F k) x)
    {h r : ℝ} (hp : 0<h) (rp : 0<r) (clear : h<R-dist x a) (room : r<R-dist x a)
    (gap : ∀ t∈Ioo (0:ℝ) h, ¬extremeOn Ω F (x+t • v)) {s t : ℝ} (hs : |s|<r/2) (ht : t∈Ioo 0 (h/2)) :
    gapRuling Ω (F k) (x+s • u+t • v)=gapTangentPlane Ω F j k x := by
  obtain ⟨_,p,contact,cap⟩ := S.independent_gap_contact hx ex jk diff vu vd hp clear room gap
  let y := x+s • u+t • v
  have yh := in_triangle (x:=x) (v:=v) hp rp uu ud hs ht
  have cy := contact yh
  have inU : u∈gapFlatSpace Ω (F k) y := by
    apply gap_flat_of_contact_neighborhood (S.convex k) cy
    have near : ∀ᶠ d : ℝ in 𝓝 0, |s+d|<r/2 :=
      (isOpen_lt (continuous_const.add continuous_id).abs continuous_const).mem_nhds (by simpa using hs)
    filter_upwards [near] with d hd
    exact (show y+d • u=x+(s+d) • u+t • v by dsimp [y]; module) ▸ contact (in_triangle hp rp uu ud hd ht)
  have inV : v∈gapFlatSpace Ω (F k) y := by
    apply gap_flat_of_contact_neighborhood (S.convex k) cy
    have near : ∀ᶠ d : ℝ in 𝓝 0, t+d∈Ioo 0 (h/2) :=
      (isOpen_Ioo.preimage (continuous_const.add continuous_id)).mem_nhds (by simpa using ht)
    filter_upwards [near] with d hd
    exact (show y+d • v=x+s • u+(t+d) • v by dsimp [y]; module) ▸ contact (in_triangle hp rp uu ud hs hd)
  have span {j : Fin 3} {w : Space 3} (n : ‖w‖=1) (dir : w∈gapFlatSpace Ω (F j) x) :
      ℝ ∙ w=gapFlatSpace Ω (F j) x := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr dir)
        (by rw [finrank_span_singleton (norm_ne_zero_iff.mp (n.trans_ne one_ne_zero)),(S.flat_chord hx ex j).1])
  have sub : (gapTangentPlane Ω F j k x).direction ≤ gapFlatSpace Ω (F k) y := by
    rw [gapTangentPlane,AffineSubspace.direction_mk',← span vu vd,← span uu ud]
    exact sup_le ((Submodule.span_singleton_le_iff_mem ..).mpr inV) ((Submodule.span_singleton_le_iff_mem ..).mpr inU)
  have yp : y∈gapTangentPlane Ω F j k x := by
    apply AffineSubspace.mem_mk'.mpr
    change y-x∈_
    rw [show y-x=s • u+t • v by dsimp [y]; abel]
    exact (gapFlatSpace Ω (F j) x ⊔ gapFlatSpace Ω (F k) x).add_mem ((show gapFlatSpace Ω (F k) x ≤ _ from le_sup_right) ((gapFlatSpace Ω (F k) x).smul_mem s ud))
      ((show gapFlatSpace Ω (F j) x ≤ _ from le_sup_left) ((gapFlatSpace Ω (F j) x).smul_mem t vd))
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (AffineSubspace.self_mem_mk' y _) yp).mpr
  rw [AffineSubspace.direction_mk']
  exact (cap y yh).antisymm sub

end AFEquality.Parabolic

