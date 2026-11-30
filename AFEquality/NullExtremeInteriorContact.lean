/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NullExtremeInteriorChordBox

/-! A single supporting covector picks out a single chord in the local box.
Horizontal slices are strictly convex, including on the closed testing disk. -/

noncomputable section
namespace AFEquality.NullExtremeInterior.ChordPatch
open Set Metric Module Parabolic
variable {Ω : Set (Space 3)} {f : Space 3 → ℝ} (P : ChordPatch Ω f)

theorem line_of_shared_subgradient (cv : ConvexOn ℝ Ω f) {x y : Space 3} (hx : x ∈ P.O) (hy : y ∈ P.O)
    {p : Space 3 →L[ℝ] ℝ} (px : p ∈ subgradOn Ω f x) (py : p ∈ subgradOn Ω f y) :
    y-x ∈ ℝ ∙ atHeight (P.slope x) 1 := by
  let m := (1/2:ℝ) • x+(1/2:ℝ) • y
  have mo : m ∈ P.O := P.convexSet hx hy (by norm_num) (by norm_num) (by norm_num)
  have pm : m ∈ contactSet Ω f p := convex_contactSet cv p ⟨P.inside hx,px⟩ ⟨P.inside hy,py⟩
    (by norm_num) (by norm_num) (by norm_num)
  have plus : m+(1/2:ℝ) • (y-x) = y := by dsimp [m]; module
  have minus : m-(1/2:ℝ) • (y-x) = x := by dsimp [m]; module
  have flat : y-x ∈ flatDirectionsOn Ω f m := by
    refine ⟨1/2,by norm_num,by rw [plus]; exact P.inside hy,by rw [minus]; exact P.inside hx,?_⟩
    rw [plus,minus]
    have a := contact_intercept (show y ∈ contactSet Ω f p from ⟨P.inside hy,py⟩) pm
    have b := contact_intercept (show x ∈ contactSet Ω f p from ⟨P.inside hx,px⟩) pm
    simp only [m,map_add,map_smul,smul_eq_mul] at a b
    linarith
  have mem : y-x ∈ gapFlatSpace Ω f m := Submodule.subset_span flat
  have base : x ∈ gapRuling Ω f m := by
    apply AffineSubspace.mem_mk'.mpr
    rw [vsub_eq_sub,show x-m = (-(1/2):ℝ) • (y-x) by dsimp [m]; module]
    exact (gapFlatSpace Ω f m).smul_mem _ mem
  rw [P.along m mo x hx base,← P.line m mo]
  exact mem

theorem label_eq_of_contact (cv : ConvexOn ℝ Ω f) {x y : Space 3} (hx : x ∈ P.O) (hy : y ∈ P.O)
    {p : Space 3 →L[ℝ] ℝ} (px : p ∈ subgradOn Ω f x) (py : p ∈ subgradOn Ω f y) :
    P.label y=P.label x := by
  have mem := P.line_of_shared_subgradient cv hx hy px py
  have line : y ∈ gapRuling Ω f x := AffineSubspace.mem_mk'.mpr (by rw [P.line x hx]; exact mem)
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp mem
  have eq : y=x+r • atHeight (P.slope x) 1 := by rw [hr]; abel
  rw [label,label,project,project,P.along x hx y hy line]
  have hor : horizontal y=horizontal x+r • P.slope x := by
    rw [eq]; ext j; fin_cases j <;> simp [horizontal,atHeight]
  have vert : y 2=x 2+r := by rw [eq]; simp
  rw [hor,vert,add_smul]; abel

theorem strict_slice (op : IsOpen Ω) (cv : ConvexOn ℝ Ω f) {K : Set (Space 2)} (ck : Convex ℝ K)
    (s : ℝ) (fit : ∀ y ∈ K, atHeight y s ∈ P.O) : StrictConvexOn ℝ K (fun y => f (atHeight y s)) := by
  refine ⟨ck,?_⟩
  intro x hx y hy ne a b ha hb ab
  let u := atHeight x s
  let v := atHeight y s
  let m := a • u+b • v
  have um := P.inside (fit _ hx)
  have vm := P.inside (fit _ hy)
  have mo : m ∈ P.O := P.convexSet (fit _ hx) (fit _ hy) ha.le hb.le ab
  have hm : m=atHeight (a • x+b • y) s := by
    dsimp [m,u,v]; rw [← atHeight_smul,← atHeight_smul,← atHeight_add,← add_mul,ab,one_mul]
  change f (atHeight (a • x+b • y) s)< a*f u+b*f v
  rw [← hm]
  by_contra! fail
  obtain ⟨p,pm⟩ := subgradOn_nonempty op cv (P.inside mo)
  have atU := pm u um
  have atV := pm v vm
  have relation : a*p (u-m)+b*p (v-m)=0 := by
    rw [← smul_eq_mul,← map_smul,← smul_eq_mul,← map_smul,← map_add,← map_zero p]
    congr 1; dsimp [m]; rw [show b=1-a by linarith]; module
  have support (z : Space 3) (h : f z=f m+p (z-m)) : p ∈ subgradOn Ω f z := by
    intro q hq
    have bound := pm q hq
    rw [h]
    simp only [map_sub] at bound ⊢
    linarith
  have ux : p ∈ subgradOn Ω f u := support _ (by
    have bound := mul_nonneg hb.le (sub_nonneg.mpr atV)
    apply le_antisymm _ atU
    apply (mul_le_mul_iff_right₀ ha).mp
    nlinarith only [fail,relation,bound,show a*f m+b*f m=f m by rw [← add_mul,ab,one_mul]])
  have vy : p ∈ subgradOn Ω f v := support _ (by
    have bound := mul_nonneg ha.le (sub_nonneg.mpr atU)
    apply le_antisymm _ atV
    apply (mul_le_mul_iff_right₀ hb).mp
    nlinarith only [fail,relation,bound,show a*f m+b*f m=f m by rw [← add_mul,ab,one_mul]])
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp
    (P.line_of_shared_subgradient cv (fit _ hx) (fit _ hy) ux vy)
  have rz : r=0 := by
    simpa only [u,v,PiLp.smul_apply,smul_eq_mul,height_atHeight,PiLp.sub_apply,sub_self,mul_one] using (congrArg (fun z : Space 3 => z 2) hr)
  have same : v=u := sub_eq_zero.mp (by simpa only [rz,zero_smul] using hr.symm)
  exact ne (by simpa [u,v] using congrArg horizontal same.symm)

end AFEquality.NullExtremeInterior.ChordPatch
