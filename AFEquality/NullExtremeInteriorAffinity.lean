/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NullExtremeInteriorChordBox

/-! Uniform two-sided chord affinity and transport of planar subgradients. -/

noncomputable section
namespace AFEquality.NullExtremeInterior.ChordPatch
open Set Metric Filter Parabolic
open scoped Topology
variable {Ω : Set (Space 3)} {f : Space 3 → ℝ} (P : ChordPatch Ω f)

theorem affine_on_line (op : IsOpen Ω) (cv : ConvexOn ℝ Ω f) {z : Space 3} (hz : z ∈ P.O) :
    ∃ m : ℝ, ∀ t : ℝ, z+t • atHeight (P.slope z) 1 ∈ P.O →
      f (z+t • atHeight (P.slope z) 1)=f z+t*m := by
  obtain ⟨p,hp⟩ := subgradOn_nonempty op cv (P.inside hz)
  let D := atHeight (P.slope z) 1
  refine ⟨p D,?_⟩
  intro t ht
  have line : z+t • D ∈ gapRuling Ω f z := by
    apply AffineSubspace.mem_mk'.mpr
    rw [P.line z hz,vsub_eq_sub,add_sub_cancel_left]
    exact Submodule.mem_span_singleton.mpr ⟨t,rfl⟩
  have hp' := (P.subgrad z hz _ ht line).symm ▸ hp
  have h := contact_intercept (show z+t • D ∈ contactSet Ω f p from ⟨P.inside ht,hp'⟩)
    (show z ∈ contactSet Ω f p from ⟨P.inside hz,hp⟩)
  simp only [map_add,map_smul,smul_eq_mul] at h
  linarith

/-- Locally a single interval of parameters works for every base point in
the neighborhood, even for a nonsmooth convex entry. -/
theorem uniform_two_sided_affinity (op : IsOpen Ω) (cv : ConvexOn ℝ Ω f) {x : Space 3} (hx : x ∈ P.O) :
    ∃ V ∈ 𝓝 x, ∃ l > (0:ℝ), ∀ y ∈ V, ∀ t ∈ Ioo (-l) l,
      let D := atHeight (P.slope y) 1
      y+t • D ∈ P.O ∧ y-t • D ∈ P.O ∧ f (y+t • D)+f (y-t • D)=2*f y := by
  let D (y) := atHeight (P.slope y) 1
  have cp : ContinuousAt (fun z => (P.slope z,(1:ℝ))) x :=
    (P.continuousSlope.continuousAt (P.openSet.mem_nhds hx)).prodMk continuousAt_const
  have cD : ContinuousAt D x := ContinuousAt.comp (f := fun z => (P.slope z,(1:ℝ)))
    (g := fun p : Space 2 × ℝ => atHeight p.1 p.2) (x := x) continuous_atHeight.continuousAt cp
  have cd : ContinuousAt (fun p : Space 3 × ℝ => D p.1) (x,0) := cD.comp
    (f := Prod.fst) (x := (x,0)) continuous_fst.continuousAt
  have shift : ContinuousAt (fun p : Space 3 × ℝ => p.1+p.2 • D p.1) (x,0) :=
    continuous_fst.continuousAt.add (continuous_snd.continuousAt.smul cd)
  have near : ∀ᶠ p : Space 3 × ℝ in 𝓝 (x,0), p.1+p.2 • D p.1 ∈ P.O :=
    shift (P.openSet.mem_nhds (by simpa using hx))
  obtain ⟨l,lp,all⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨ball x l ∩ P.O,inter_mem (ball_mem_nhds _ lp) (P.openSet.mem_nhds hx),l,lp,?_⟩
  rintro y ⟨hy,yo⟩ t ht
  have small : |t| < l := abs_lt.mpr ht
  have pos := all (show (y,t) ∈ ball (x,0) l from max_lt (mem_ball.mp hy) (by simpa [Real.dist_eq] using small))
  have neg := all (show (y,-t) ∈ ball (x,0) l from max_lt (mem_ball.mp hy) (by simpa [Real.dist_eq] using small))
  obtain ⟨m,hm⟩ := P.affine_on_line op cv yo
  change y+(-t) • atHeight (P.slope y) 1 ∈ P.O at neg
  simp only [neg_smul,← sub_eq_add_neg] at neg
  refine ⟨pos,neg,?_⟩
  have h1 := hm t pos
  have h2 := hm (-t) (by simpa only [neg_smul,← sub_eq_add_neg] using neg)
  simp only [neg_smul,← sub_eq_add_neg] at h2
  linarith

private theorem mix_at_height {a b : ℝ} (hab : a+b=1) (x y : Space 2) (s r : ℝ) :
    a • atHeight x s+b • atHeight y r=atHeight (a • x+b • y) (a*s+b*r) := by
  rw [← atHeight_smul,← atHeight_smul,← atHeight_add]

/-- Horizontal slice subgradients are preserved all along a chord. The
comparison takes a convex combination with a chord point beyond the
testing slice, so it applies verbatim on a closed horizontal disk. -/
theorem slice_subgrad (op : IsOpen Ω) (cv : ConvexOn ℝ Ω f)
    (K : Set (Space 2)) (ck : Convex ℝ K) {I : Set ℝ} (oi : IsOpen I) (zero : (0:ℝ)∈I)
    {y : Space 2} (fit : ∀ z ∈ K, ∀ s ∈ I, atHeight z s ∈ P.O)
    (inside : ∀ s ∈ I, y+s • P.w y ∈ K) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    subgradOn K (fun z => f (atHeight z s)) (y+s • P.w y) =
      subgradOn K (fun z => f (atHeight z t)) (y+t • P.w y) := by
  let w := P.w y
  let X (t : ℝ) := y+t • w
  have yo : atHeight y 0 ∈ P.O := fit _ (by simpa using inside 0 zero) _ zero
  obtain ⟨m,aff⟩ := P.affine_on_line op cv yo
  have val (r : ℝ) (hr : r ∈ I) : f (atHeight (X r) r)=f (atHeight y 0)+r*m := by
    change f (chartPoint P.w y r)=_
    rw [chartPoint_eq_line]
    apply aff
    change atHeight y 0+r • atHeight (P.w y) 1 ∈ P.O
    rw [← chartPoint_eq_line P.w y r]; exact fit _ (inside r hr) _ hr
  suffices imp : ∀ s ∈ I, ∀ t ∈ I, subgradOn K (fun z => f (atHeight z s)) (X s) ⊆
      subgradOn K (fun z => f (atHeight z t)) (X t) from Set.Subset.antisymm (imp s hs t ht) (imp t ht s hs)
  intro s hs t ht p hp z hz
  have cont : Continuous (fun h : ℝ => s+h*(s-t)) := by fun_prop
  have near : ∀ᶠ h : ℝ in 𝓝 0, s+h*(s-t) ∈ I := (cont.tendsto 0) (oi.mem_nhds (by simpa using hs))
  obtain ⟨h,hr,hp0⟩ := ((near.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ h : ℝ in 𝓝[>] 0, 0<h)).exists
  let r := s+h*(s-t)
  let a := h/(1+h)
  let b := (1+h)⁻¹
  have den : 0<1+h := by linarith
  have ap : 0<a := div_pos hp0 den
  have bp : 0<b := inv_pos.mpr den
  have ab : a+b=1 := by dsimp [a,b]; field_simp; ring
  have htgt : a*t+b*r=s := by dsimp [a,b,r]; field_simp; ring
  have hi := cv.2 (P.inside (fit _ hz _ ht)) (P.inside (fit _ (inside r hr) _ hr)) ap.le bp.le ab
  rw [mix_at_height ab,htgt] at hi
  have lo := hp (a • z + b • X r) (ck hz (inside r hr) ap.le bp.le ab)
  have diff : a • z+b • X r-X s = a • (z-X t) := by
    dsimp [X]
    rw [← htgt,show b=1-a by linarith]
    module
  rw [diff,map_smul,smul_eq_mul] at lo
  change f (atHeight (a • z + b • X r) s) ≤ a * f (atHeight z t)+b*f (atHeight (X r) r) at hi
  rw [val r hr] at hi
  change f (atHeight (X s) s) + a*p (z-X t) ≤ _ at lo
  rw [val s hs] at lo
  change f (atHeight (X t) t)+p (z-X t) ≤ f (atHeight z t)
  rw [val t ht]
  apply (mul_le_mul_iff_right₀ ap).mp
  nlinarith only [hi,lo,show a*(f (atHeight y 0))+b*(f (atHeight y 0))=f (atHeight y 0) by rw [← add_mul,ab,one_mul],
    show a*t*m+b*r*m=s*m by rw [← add_mul,htgt]]

end AFEquality.NullExtremeInterior.ChordPatch
