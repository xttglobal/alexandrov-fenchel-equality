/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.AlignedDirectionCoordinates

/-! An interval of base points with long planar partner segments fills
a two-dimensional neighborhood. Shortening to a fixed transverse height
gives compact interval fibers of possible slopes. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module Filter
open scoped Topology

private theorem inherit_midpoint_flat {f : Space 3 → ℝ} (hf : ConvexOn ℝ univ f) (y w : Space 3)
    (mid : f (y+w)+f (y-w)=2*f y) {t : ℝ} (ht : |t|≤1) :
    Submodule.span ℝ (symmetricFlatDirections f (y+t • w)) ≤ Submodule.span ℝ (symmetricFlatDirections f y) := by
  obtain ⟨p,hp⟩ := subgradOn_nonempty isOpen_univ hf (mem_univ y)
  let C := contactSet univ f p
  have cy : y ∈ C := ⟨trivial,hp⟩
  have cv : Convex ℝ C := convex_contactSet hf p
  have inside := (gap_contact_symmetric cy (mem_univ _) (mem_univ _) (midpoint_scale hf mid ht)).1
  have dirs (z : Space 3) (hz : z ∈ C) :
      symmetricFlatDirections f z = (lineGerms C cv z hz : Set _) := by
    rw [← flatDirectionsOn_univ,flatDirectionsOn_eq_lineGerms hf hz.1 hz.2]
  have inG : w ∈ lineGerms C cv y cy := by
    apply (Set.ext_iff.mp (dirs y cy) w).mp
    exact ⟨1,zero_lt_one,by simpa using mid⟩
  have face : y+t • w ∈ flatFace C cv y cy := ⟨inside,by simpa using (lineGerms C cv y cy).smul_mem t inG⟩
  rw [dirs _ inside,dirs _ cy,Submodule.span_eq,Submodule.span_eq]
  exact lineGerms_le_of_mem_flatFace cv cy face

theorem aligned_chart_disk {f : Space 3 → ℝ} (hf : ConvexOn ℝ univ f) (x : Space 3) (d v : Sphere 3)
    (H : Submodule ℝ (Space 3)) (u q : Space 3 →L[ℝ] ℝ)
    (qv : q v.val=1) (coords : ∀ z ∈ H, u z • d.val+q z • v.val=z)
    (line : symmetricFlatDirections f x ⊆ (ℝ ∙ v.val : Submodule ℝ (Space 3)))
    {ρ r : ℝ} (hp : 0<ρ) (rp : 0<r)
    (axial : ∀ s : ℝ, |s|<ρ →
      Submodule.span ℝ (symmetricFlatDirections f (x+s • d.val)) ≤ H ∧
      ∃ w : Space 3, ‖w‖=r ∧ f (x+s • d.val+w)+f (x+s • d.val-w)=2*f (x+s • d.val)) :
    ∃ δ>0, ∀ z ∈ ball x δ, z-x ∈ H → Submodule.span ℝ (symmetricFlatDirections f z) ≤ H := by
  have cont := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  obtain ⟨ε,ep,trans⟩ := near_rank_one_transverse cont x v line q qv rp
  let c := min ε ρ/2
  let h := r/2
  let M := ‖u‖*r/h+1
  have cp : 0<c := by dsimp [c]; positivity
  have hpos : 0<h := by dsimp [h]; positivity
  let I := Icc (-c) c
  let B := Icc (-M) M
  let center (s : ℝ) := x+s • d.val
  let w (b : ℝ) := h • (b • d.val+v.val)
  let G := (I ×ˢ B) ∩ {p : ℝ × ℝ | f (center p.1+w p.2)+f (center p.1-w p.2)=2*f (center p.1)}
  have compact : IsCompact G := (isCompact_Icc.prod isCompact_Icc).inter_right (by apply isClosed_eq <;> dsimp [center,w] <;> fun_prop)
  have param (s : ℝ) (hs : s ∈ I) : |s|<ρ ∧ center s ∈ ball x ε := by
    have le := abs_le.mpr hs
    have sma := min_le_left ε ρ
    have smb := min_le_right ε ρ
    change |s|≤min ε ρ/2 at le
    refine ⟨by linarith,?_⟩
    change dist (x+s • d.val) x<ε
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,mem_sphere_zero_iff_norm.mp d.property,mul_one,Real.norm_eq_abs]
    linarith
  have choice (s : ℝ) (hs : s ∈ I) : ∃ b, (s,b) ∈ G := by
    obtain ⟨sub,z,norm,mid⟩ := axial s (param _ hs).1
    have ht := trans _ (param _ hs).2 z norm mid
    have nq : q z≠0 := fun e => by rw [e,abs_zero] at ht; linarith
    have inH := sub (Submodule.subset_span (show z ∈ symmetricFlatDirections f (center s) from ⟨1,zero_lt_one,by simpa [center] using mid⟩))
    let b := u z / q z
    have ub : |u z| ≤ ‖u‖*r := by simpa only [Real.norm_eq_abs,norm] using u.le_opNorm z
    have sb : |b|≤M := by
      rw [show |b|=|u z|/|q z| from abs_div ..]
      exact (div_le_div₀ (by positivity) ub hpos (le_of_lt ht)).trans (by dsimp [M]; linarith)
    refine ⟨b,⟨hs,abs_le.mp sb⟩,?_⟩
    have sc : |h/q z|≤1 := by rw [abs_div,abs_of_pos hpos]; exact (div_le_one (abs_pos.mpr nq)).mpr ht.le
    have zw : w b=(h/q z) • z := by
      have horizontal : h*b=(h/q z)*u z := by simp only [b,div_eq_mul_inv]; ring
      have vertical : (h/q z)*q z=h := div_mul_cancel₀ _ nq
      calc
        w b = (h/q z) • (u z • d.val+q z • v.val) := by
          simp only [w,smul_add,smul_smul,horizontal,vertical]
        _ = (h/q z) • z := congrArg (fun a : Space 3 => (h/q z) • a) (coords z inH)
    change f (center s+w b)+f (center s-w b)=2*f (center s)
    rw [zw]
    exact midpoint_scale hf mid sc
  have project : Prod.fst '' G=I := Subset.antisymm (by rintro _ ⟨p,hp,rfl⟩; exact hp.1.1)
    (fun s hs => by obtain ⟨b,hb⟩ := choice s hs; exact ⟨(s,b),hb,rfl⟩)
  have fibers (s : ℝ) (_ : s ∈ I) : Convex ℝ {b : ℝ | (s,b) ∈ G} := by
    intro a ha b hb α β ap bp one
    have bound := convex_Icc (-M) M ha.1.2 hb.1.2 ap bp one
    have mid := convex_midpoint_offsets hf (center s) ha.2 hb.2 ap bp one
    have eq : w (α • a+β • b)=α • w a+β • w b := by
      calc
        w (α • a+β • b) = h • ((α*a+β*b) • d.val+(α+β) • v.val) := by rw [one,one_smul]; rfl
        _ = _ := by dsimp [w]; module
    refine ⟨⟨ha.1.1,bound⟩,?_⟩
    change f (center s+w (α • a+β • b))+f (center s-w (α • a+β • b))=2*f (center s)
    rw [eq]
    exact mid
  have near : ∀ᶠ z in nhds x, |u (z-x)|<c/2 ∧ |q (z-x)|<h ∧ |q (z-x)| * M<c/2 := by
    have cu : Continuous (fun z : Space 3 => |u (z-x)|) := by fun_prop
    have cq : Continuous (fun z : Space 3 => |q (z-x)|) := by fun_prop
    have op := (isOpen_lt cu (continuous_const (y := c/2))).inter
      ((isOpen_lt cq (continuous_const (y := h))).inter (isOpen_lt (cq.mul_const M) (continuous_const (y := c/2))))
    apply op.mem_nhds
    change |u (x-x)|<c/2 ∧ |q (x-x)|<h ∧ |q (x-x)| * M<c/2
    simpa using And.intro (half_pos cp) (And.intro hpos (half_pos cp))
  obtain ⟨δ,dp,localBox⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨δ,dp,?_⟩
  intro z hz hH
  obtain ⟨hu,hq,small⟩ := localBox hz
  let t := q (z-x)
  let a := u (z-x)
  let g (p : ℝ × ℝ) := p.1+t*p.2
  obtain ⟨bl,hl⟩ := choice (-c) ⟨le_rfl,neg_le_self cp.le⟩
  obtain ⟨br,hr⟩ := choice c ⟨neg_le_self cp.le,le_rfl⟩
  have control (b : ℝ) (hb : b ∈ B) : |t*b|<c/2 := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (abs_le.mpr hb) (abs_nonneg t)).trans_lt small
  have lo : g (-c,bl) ≤ a := by dsimp only [g,a]; linarith [(abs_lt.mp hu).1,(abs_lt.mp (control bl hl.1.2)).2]
  have hi : a ≤ g (c,br) := by dsimp only [g,a]; linarith [(abs_lt.mp hu).2,(abs_lt.mp (control br hr.1.2)).1]
  obtain ⟨⟨s,b⟩,good,ev⟩ := compact_interval_sweep compact isPreconnected_Icc project fibers g (by dsimp [g]; fun_prop) hl hr lo hi
  have eq : center s+(t/h) • w b=z := by
    have coeff : s+t*b=u (z-x) := ev
    calc
      center s+(t/h) • w b = x+(s+t*b) • d.val+t • v.val := by
        dsimp [center,w]; rw [smul_smul,div_mul_cancel₀ _ hpos.ne']; module
      _ = x+(u (z-x) • d.val+q (z-x) • v.val) := by rw [coeff]; abel
      _ = z := by rw [coords _ hH,add_sub_cancel]
  have scale : |t/h|≤1 := by rw [abs_div,abs_of_pos hpos]; exact (div_le_one hpos).mpr hq.le
  rw [← eq]
  exact (inherit_midpoint_flat hf (center s) (w b) good.2 scale).trans (axial s (param _ good.1.1).1).1

end AFEquality.Parabolic
