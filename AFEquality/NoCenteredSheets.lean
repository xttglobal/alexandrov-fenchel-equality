/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SheetProfile
import AFEquality.SheetTransportNull
import AFEquality.SheetLimitContradiction
import AFEquality.CompactSlopeCut
import AFEquality.RulingGapStripFamilySheets

/-! The local sheet obstruction from the ruled triple and its mixed-nullity. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Extrusion
open scoped Topology

private theorem small_transverse_bend (G : Space 3 → ℝ) (cg : Continuous G)
    (bend : G (gridPoint 0 1)+G (gridPoint 0 (-1))-2*G (gridPoint 0 0)=1) :
    ∃ h∈Ioo (0:ℝ) 1, 2*G (xyz 0 0 h)<G (xyz 0 (-1) h)+G (xyz 0 1 h) := by
  have row (t : ℝ) : Continuous (fun h : ℝ => G (xyz 0 t h)) := cg.comp (by unfold xyz; fun_prop)
  have strict : 2*G (xyz 0 0 0)<G (xyz 0 (-1) 0)+G (xyz 0 1 0) := by
    simp only [gridPoint,zero_mul] at bend
    linarith
  have near := (isOpen_lt (continuous_const.mul (row 0)) ((row (-1)).add (row 1))).mem_nhds strict
  have gt : ∀ᶠ h : ℝ in 𝓝[>] 0, 0<h := self_mem_nhdsWithin
  obtain ⟨h,lo,hi,b⟩ := (gt.and (((gt_mem_nhds (show (0:ℝ)<1 by norm_num)).and near).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨h,⟨lo,hi⟩,b⟩

/-- A comparable positive sequence of sheets is impossible on an adapted
centered patch of a ruled triple with zero mixed Monge–Ampère mass. -/
theorem no_centered_positive_sheets {Ω A P N : Set (Space 3)} (op : IsOpen Ω)
    (oa : IsOpen A) (ca : IsCompact (closure A)) (ao : closure A⊆Ω)
    (on : IsOpen N) (cvN : Convex ℝ N) (na : N⊆A)
    {F : Fin 3 → Space 3 → ℝ} (cv : ∀ j, ConvexOn ℝ Ω (F j)) (zero : mixedMongeAmpereMass Ω A F=0)
    (piece : RuledPiece Ω P F) (adapt : ∀ x∈N, height x=0 → x∈P)
    {L a : ℝ} (lp : 0<L) (ap : 0<a) (patch : ∀ s∈Icc (-L) L, ∀ t∈Icc (-4*a) (4*a), gridPoint s t∈N)
    {η : ℕ → ℝ × ℝ → ℝ} {K : ℝ} (sheet : LocalRuledSheets N (F 1) 1 η K) : False := by
  let z := sheetProjection (gridPoint 0 0)
  have zn := patch 0 ⟨by linarith,by linarith⟩ 0 ⟨by linarith,by linarith⟩
  have zm : z∈sheetProjection '' N := mem_image_of_mem _ zn
  have kp := sheet.comparison_positive
  have ep (n x) (hx : x∈sheetProjection '' N) : 0<η n x := by simpa using sheet.side n x hx
  let δ := fun n => η n z/(2*K)
  have dp (n) : 0<δ n := div_pos (ep n z zm) (by positivity)
  have dt : Tendsto δ atTop (𝓝 0) := by simpa [δ] using (sheet.small.tendsto_at zm).div_const (2*K)
  let H := 2*K*K
  have lo (n x) (xn : x∈N) : δ n ≤ η n (sheetProjection x) := by
    have xm := mem_image_of_mem sheetProjection xn
    have comp := sheet.compare n z zm _ xm
    rw [abs_of_pos (ep n z zm),abs_of_pos (ep n _ xm)] at comp
    apply (div_le_iff₀ (by positivity : 0<2*K)).mpr
    nlinarith [mul_pos kp (ep n _ xm)]
  have hi (n x) (xn : x∈N) : η n (sheetProjection x) ≤ H*δ n := by
    have xm := mem_image_of_mem sheetProjection xn
    have comp := sheet.compare n _ xm z zm
    rw [abs_of_pos (ep n _ xm),abs_of_pos (ep n z zm)] at comp
    convert comp using 1 <;> dsimp [H,δ] <;> field_simp <;> ring
  have inc := na.trans (subset_closure.trans ao)
  obtain ⟨gAff,gFlat⟩ := piece.double_affinity op cvN inc adapt (i:=2) (by decide) (cv 2)
  obtain ⟨fAff,fFlat⟩ := piece.double_affinity op cvN inc adapt (i:=1) (by decide) (cv 1)
  let w := 2+32*H/L
  let M := 2+max 1 (max w (H+L/2*w))
  have big : 1<M := by dsimp [M]; linarith [le_max_left (1:ℝ) (max w (H+L/2*w))]
  have mp : 0<M := by linarith
  have wide : w≤M := by dsimp [M]; linarith [le_max_left w (H+L/2*w),le_max_right (1:ℝ) (max w (H+L/2*w))]
  have tall : H+L/2*w≤M := by dsimp [M]; linarith [le_max_right w (H+L/2*w),le_max_right (1:ℝ) (max w (H+L/2*w))]
  obtain ⟨S⟩ := exists_sheetProfile op on inc (cv 2) gAff gFlat lp big ap patch δ dp dt
  let W := sheetFrame L M lp mp
  let D := sheetOpenBlock (L/12) (2*M)
  let O := sheetTestSlab L M
  have od : IsOpen D := sheetOpenBlock_open ..
  have di : D ⊆ interior W.region := sheetFrame_inner lp mp
  have wd := di.trans (interior_subset.trans W.subset)
  let Pn (n : ℕ) := sheetDilation (S.center n) (δ (S.k n))
  have into (n) : MapsTo (Pn n) W.domain Ω := fun x hx => inc (S.into n hx)
  let old (n) (i : Fin 3) : W.Entry := ⟨(F i) ∘ Pn n,convexOn_sheetDilation W.convex (cv i) _ _ (dp _).ne' (into n)⟩
  let G (n) : W.Entry := ⟨sheetNormalized (F 2) (S.center n) (δ (S.k n)) (S.slope n) (S.mass n),
    sheetNormalized_convex W.convex (cv 2) _ _ (dp _).ne' _ (S.mass_pos n) (into n)⟩
  let B (n) : Fin 2 → W.Entry := ![old n 0,G n]
  let U (s : ℝ) := F 0 (gridPoint s S.centerLimit)
  have line {s : ℝ} (hs : |s|≤L) : gridPoint s S.centerLimit∈N := patch _ (abs_le.mp hs) _
    ⟨by linarith [S.center_mem.1],by linarith [S.center_mem.2]⟩
  have xin (x) (hx : x∈W.domain) : gridPoint (x 0) S.centerLimit∈Ω := inc (line (by
    have h : |x 0|<L/8 := hx.1
    linarith))
  have cu : ConvexOn ℝ W.domain (fun x => U (x 0)) := by
    refine ⟨W.convex,?_⟩
    intro x hx y hy a b ha hb e
    have eq : gridPoint ((a • x+b • y) 0) S.centerLimit = a • gridPoint (x 0) S.centerLimit + b • gridPoint (y 0) S.centerLimit := by
      ext i
      fin_cases i <;> simp [gridPoint,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul] <;> nlinarith [congrArg (fun r : ℝ => r*S.centerLimit) e]
    simpa only [U,eq] using (cv 0).2 (xin _ hx) (xin _ hy) ha hb e
  let g := chartFunction 0 S.body
  have cg : ConvexOn ℝ W.domain g := (convexOn_chartFunction 0 S.body).subset (subset_univ _) W.convex
  have lim (i : Fin 2) : TendstoLocallyUniformlyOn (fun n => (B n i).val)
      ((![⟨_,cu⟩,⟨g,cg⟩] : Fin 2 → W.Entry) i).val atTop W.domain := by
    fin_cases i
    · exact locallyUniform_sheetDilation op W.isOpen ((cv 0).continuousOn op) S.center _ S.center_tendsto (dt.comp S.mono.tendsto_atTop) xin
    · exact (S.convergence.mono sheetOpenBlock_subset).tendstoLocallyUniformlyOn
  obtain ⟨h,hh,bend⟩ := small_transverse_bend g (continuousOn_univ.mp ((convexOn_chartFunction 0 S.body).continuousOn isOpen_univ)) S.unit_bend
  apply W.no_bent_limit_of_sheet_flux 0 U cu ⟨g,cg⟩ B (fun n => old n 1) lim od di (sheetTestSlab_open L M)
    inter_subset_left (L:=L/24) (b:=1) (h:=h) (R:=L) (by positivity) zero_lt_one lp
  · intro x hx
    linarith [hx.2.1]
  · intro t ht
    have ht' : |t|≤1 := abs_le.mpr ht
    change xyz 0 t h∈D ∧ |xyz 0 t h 0|<L/48 ∧ |xyz 0 t h 1|<2 ∧ 0<height _ ∧ height _<1
    simp only [height,xyz_first,xyz_second,xyz_third,abs_zero,zero_mul,sub_zero]
    refine ⟨?_,by linarith,by linarith,hh⟩
    change |xyz 0 t h 0|<_ ∧ |xyz 0 t h 1|<_ ∧ |xyz 0 t h 2|<_
    simp only [xyz_first,xyz_second,xyz_third,abs_zero,abs_of_pos hh.1]
    exact ⟨by linarith,by linarith,by linarith [hh.2]⟩
  · intro r hr
    have mid := line (s:=0) (by simpa using lp.le)
    simpa [U] using piece.odd_strict_bend op (cv 0) hr.1 (adapt _ mid (by simp [height,gridPoint]))
      (inc (line (s:=0-r) (by simpa [abs_of_pos hr.1] using hr.2.le)))
      (inc (line (s:=0+r) (by simpa [abs_of_pos hr.1] using hr.2.le)))
  · exact bend
  · intro C _ sub
    refine ⟨sheetBlock (L/24) M,sheetBlock_compact ..,sheetBlock_subset_open (by linarith) (by linarith),?_⟩
    intro n x hx xd xs
    exact rescaled_contact_width op cvN inc W.isOpen W.convex (cv 1) fAff fFlat η sheet.continuous sheet.flat
      (fun j y hy => ep j _ (mem_image_of_mem _ hy)) (fun y hy => sheet.small.tendsto_at (mem_image_of_mem _ hy))
      lp mp (dp _) wide tall (hi _) (lo _) patch wd (S.into n) (S.row n) sub hx xd xs
  · intro n Q compact
    apply W.compact_slope_cut_divergence 0 (B n) (old n 1) od di _ Q compact
    have zero' := sheet_normalized_null W 0 op oa ca ao ⟨_,na zn⟩ od di F cv zero _ _ (dp _).ne' (S.slope n)
      (S.mass_pos n) (into n) (fun x hx => na (S.into n (wd hx)))
    have eq : Fin.cons (old n 1) (B n)=(![old n 1,old n 0,G n] : Fin 3 → W.Entry) := by funext j; fin_cases j <;> rfl
    rwa [eq]

end AFEquality.Parabolic

