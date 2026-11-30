/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SheetContactConfinement
import AFEquality.RuledSegmentWidth
import AFEquality.MixedHessianFlux
import AFEquality.LocalMongeAmpere

/-! A compact transverse core and its full slope saturation. The width
estimate for two endpoints of a common contact directly bounds this
saturation inside the cylinder. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric
open scoped Topology
open Extrusion.MixedChartWindow
variable {Ω N : Set (Space 3)} {f : Space 3 → ℝ}

theorem compact_core_slopes (op : IsOpen Ω) (cv : ConvexOn ℝ Ω f) {K : Set (Space 3)}
    (compact : IsCompact K) (inc : K ⊆ Ω) : IsCompact (subgradientImage Ω K f) := by
  have c := (compact_subgradOn_graph op compact inc cv).image continuous_snd
  convert c using 1
  ext p
  constructor
  · rintro ⟨x,hx,hp⟩
    exact ⟨(x,p),⟨hx,hp⟩,rfl⟩
  · rintro ⟨⟨x,q⟩,⟨hx,hq⟩,e⟩
    change q=p at e
    exact ⟨x,hx,e ▸ hq⟩

/-- A contact vessel suitable for the compact-slope version of the vessel theorem. -/
def contactVessel (Ω K : Set (Space 3)) (f : Space 3 → ℝ) :=
  slopeHit Ω f (subgradientImage Ω K f)

theorem core_subset_contactVessel (op : IsOpen Ω) (cv : ConvexOn ℝ Ω f) {K : Set (Space 3)}
    (inc : K ⊆ Ω) : K ⊆ contactVessel Ω K f := by
  intro x hx
  obtain ⟨p,hp⟩ := subgradOn_nonempty op cv (inc hx)
  exact ⟨inc hx,p,hp,x,hx,hp⟩

/-- The tube of slope contacts through a compact core is controlled by
the sheet heights in the local window. The transverse bounds use the
shared slope, with no shape or endpoint regularity assumption on the sheets. -/
theorem contactVessel_centered_bounds (hc : ConvexOn ℝ Ω f) (cv : Convex ℝ N) (inc : N ⊆ Ω)
    (aff : affineOnDoubleRulings N f) (flat : doubleRulingFlats N f)
    (η : ℕ → ℝ × ℝ → ℝ) (cont : ∀ n, ContinuousOn (η n) (sheetProjection '' N))
    (ruled : ∀ n, sheetChordFlats N f (η n)) (pos : ∀ n x, x ∈ N → 0 < η n (sheetProjection x))
    (shrinks : ∀ x ∈ N, Tendsto (fun n => η n (sheetProjection x)) atTop (𝓝 0))
    {K : Set (Space 3)} {n : ℕ} {H L d c : ℝ} (hL : 0 < L)
    (core : ∀ x ∈ K, x ∈ N ∧ 0 < height x ∧ height x < η n (sheetProjection x) ∧
      |x 0| ≤ L/2 ∧ |x 1-c| ≤ d)
    (upper : ∀ y ∈ N, η n (sheetProjection y) ≤ H) {y : Space 3}
    (yv : y ∈ contactVessel Ω K f) (yn : y ∈ N) (ys : |y 0| ≤ L/2)
    (patch : ∀ x ∈ K, ∀ t ∈ uIcc (x 1) (y 1), ∀ s ∈ Icc (-L) L, gridPoint s t ∈ N) :
    0 < height y ∧ height y ≤ H ∧ |y 1-c| ≤ d + 32*H/L ∧
      |y 2-c*y 0| ≤ H + |y 0| *(d + 32*H/L) := by
  obtain ⟨yo,p,py,x,xk,px⟩ := yv
  obtain ⟨xn,xpos,xb,xs,xt⟩ := core x xk
  have xc : x ∈ contactSet Ω f p := ⟨inc xn,px⟩
  have yc : y ∈ contactSet Ω f p := ⟨yo,py⟩
  have band := contact_confined_by_sheets hc cv η cont ruled pos shrinks ⟨xc,xn⟩ xpos xb y ⟨yc,yn⟩
  have yh := band.2.trans (upper y yn)
  have width := double_contact_segment_width hc inc aff flat xc yc hL xs ys
    (show |height x| ≤ H by rw [abs_of_pos xpos]; exact xb.le.trans (upper x xn))
    (show |height y| ≤ H by rwa [abs_of_pos band.1]) (patch x xk)
  have yt : |y 1-c| ≤ d+32*H/L := by
    calc |y 1-c| = |(y 1-x 1)+(x 1-c)| := by congr 1; ring
         _ ≤ _ := (abs_add_le ..).trans (by linarith only [width,xt])
  refine ⟨band.1,yh,yt,?_⟩
  calc |y 2-c*y 0| = |height y+y 0*(y 1-c)| := by unfold height; congr 1; ring
       _ ≤ |height y|+|y 0*(y 1-c)| := abs_add_le .. 
       _ ≤ _ := by rw [abs_of_pos band.1,abs_mul]; exact add_le_add yh (mul_le_mul_of_nonneg_left yt (abs_nonneg _))

/-- The tube of slope contacts through a compact core is controlled by
the sheet heights in the local window. The transverse bounds use the
shared slope, with no shape or endpoint regularity assumption on the sheets. -/
theorem contactVessel_bounds (hc : ConvexOn ℝ Ω f) (cv : Convex ℝ N) (inc : N ⊆ Ω)
    (aff : affineOnDoubleRulings N f) (flat : doubleRulingFlats N f)
    (η : ℕ → ℝ × ℝ → ℝ) (cont : ∀ n, ContinuousOn (η n) (sheetProjection '' N))
    (ruled : ∀ n, sheetChordFlats N f (η n)) (pos : ∀ n x, x ∈ N → 0 < η n (sheetProjection x))
    (shrinks : ∀ x ∈ N, Tendsto (fun n => η n (sheetProjection x)) atTop (𝓝 0))
    {K : Set (Space 3)} {n : ℕ} {H L d : ℝ} (hL : 0 < L)
    (core : ∀ x ∈ K, x ∈ N ∧ 0 < height x ∧ height x < η n (sheetProjection x) ∧
      |x 0| ≤ L/2 ∧ |x 1| ≤ d)
    (upper : ∀ y ∈ N, η n (sheetProjection y) ≤ H) {y : Space 3}
    (yv : y ∈ contactVessel Ω K f) (yn : y ∈ N) (ys : |y 0| ≤ L/2)
    (patch : ∀ x ∈ K, ∀ t ∈ uIcc (x 1) (y 1), ∀ s ∈ Icc (-L) L, gridPoint s t ∈ N) :
    0 < height y ∧ height y ≤ H ∧ |y 1| ≤ d + 32*H/L ∧
      |y 2| ≤ H + |y 0| *(d + 32*H/L) := by
  simpa only [zero_mul,sub_zero] using contactVessel_centered_bounds hc cv inc aff flat η cont ruled pos shrinks
    (c := 0) hL (by simpa only [sub_zero] using core) upper yv yn ys patch

/-- A compact box containing the closed disc core of radius 6δ around (0,7δ). -/
def sheetCore (δ : ℝ) : Set (Space 3) :=
  {x | |x 0| ≤ 1/12 ∧ |x 1| ≤ 6*δ ∧ |x 2-7*δ| ≤ 6*δ}

theorem isCompact_sheetCore (δ : ℝ) : IsCompact (sheetCore δ) := by
  let B := (Icc (-(1/12:ℝ)) (1/12)) ×ˢ (Icc (-6*δ) (6*δ) ×ˢ Icc δ (13*δ))
  let make (v : ℝ × ℝ × ℝ) := xyz v.1 v.2.1 v.2.2
  have cm : Continuous make := by unfold make xyz; fun_prop
  have eq : sheetCore δ = make '' B := by
    ext x
    constructor
    · rintro ⟨a,b,c⟩
      obtain ⟨l,h⟩ := abs_le.mp c
      refine ⟨(x 0,x 1,x 2),⟨abs_le.mp a,?_,by constructor <;> linarith⟩,?_⟩
      · simpa only [mem_Icc,neg_mul] using abs_le.mp b
      · ext j
        fin_cases j <;> simp [make]
    · rintro ⟨⟨s,y,z⟩,⟨hs,hy,hz⟩,rfl⟩
      change |xyz s y z 0| ≤ _ ∧ |xyz s y z 1| ≤ _ ∧ |xyz s y z 2-7*δ| ≤ _
      simp only [xyz_first,xyz_second,xyz_third,abs_le]
      exact ⟨hs,by simpa only [mem_Icc,neg_mul] using hy,by constructor <;> linarith [hz.1,hz.2]⟩
  exact eq ▸ (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image cm

theorem sheetCore_heights {δ : ℝ} (hd : 0 < δ) {x : Space 3} (hx : x ∈ sheetCore δ) :
    δ/2 ≤ height x ∧ height x < 52*δ := by
  have product : |x 0*x 1| ≤ (1/12)*(6*δ) := by
    rw [abs_mul]
    exact mul_le_mul hx.1 hx.2.1 (abs_nonneg _) (by norm_num)
  have a := abs_le.mp product
  have b := abs_le.mp hx.2.2
  unfold height
  constructor <;> linarith [a.1,a.2,b.1,b.2]

end AFEquality.Parabolic
