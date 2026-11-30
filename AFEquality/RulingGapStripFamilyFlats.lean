/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapStripFamily
import AFEquality.RulingGapStripCoverage
import AFEquality.SheetContactConfinement
import AFEquality.MinimalContactFace

/-! The two-sided flat at a sheet point is contained in its
generating line. This supplies the sheet-flat condition from the strips. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric
open scoped Topology

/-- Propagation of the intrinsic flat from an interior chord point to
its extreme anchor. The supporting covector at the anchor supports the
entire chord because the potential is affine there. -/
theorem flat_at_chord_point_le_anchor {R : ℝ} {f : Space 3 → ℝ} (conv : ConvexOn ℝ (ball 0 R) f)
    {a : Space 3} (ain : a ∈ ball (0 : Space 3) R) (v : Sphere 3)
    (aff : lineAffinity R f a v) {t : ℝ} (inside : a+t • v.val ∈ ball 0 R) :
    flatDirectionsOn (ball 0 R) f (a+t • v.val) ⊆ flatDirectionsOn (ball 0 R) f a := by
  let N := ball (0 : Space 3) R
  obtain ⟨p,hp⟩ := subgradOn_nonempty isOpen_ball conv ain
  let C := contactSet N f p
  have cc : Convex ℝ C := convex_contactSet conv p
  have ac : a ∈ C := ⟨ain,hp⟩
  have cont := conv.continuousOn isOpen_ball
  have vg := flat_direction_of_chord_limit isOpen_ball cont (X:=fun _ => a) (V:=fun _ => v)
    tendsto_const_nhds tendsto_const_nhds ain (fun _ => aff)
  rw [flatDirectionsOn_eq_lineGerms conv ain hp] at vg
  have germ : v.val ∈ lineGerms C cc a ac := vg
  obtain ⟨r,rp,plus,_⟩ := (mem_lineGerms_iff C cc a ac _).mp germ
  obtain ⟨A,B,chord⟩ := aff
  have intercept : f a=B := by simpa using chord 0 (by simpa using ain)
  have large := chord r plus.1
  have e := contact_intercept plus ac
  rw [map_add,map_smul,smul_eq_mul] at e
  have factor : r*(A-p v.val)=0 := by linarith only [intercept,large,e]
  have slope : A=p v.val := sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_left rp.ne')
  let y := a+t • v.val
  have value : f y=f a+p y-p a := by
    dsimp [y]
    rw [chord _ inside,intercept,slope,map_add,map_smul,smul_eq_mul]
    ring
  have yc : y ∈ C := by
    refine ⟨inside,fun z hz => ?_⟩
    have hit := hp _ hz
    rw [map_sub] at hit ⊢
    linarith
  have face : y ∈ flatFace C cc a ac := by
    refine ⟨yc,?_⟩
    change (a+t • v.val)-a ∈ lineGerms C cc a ac
    rw [add_sub_cancel_left]
    exact (lineGerms C cc a ac).smul_mem t germ
  rw [flatDirectionsOn_eq_lineGerms conv inside yc.2,flatDirectionsOn_eq_lineGerms conv ain hp]
  exact lineGerms_le_of_mem_flatFace cc ac face

/-- The same sheet criterion holds after restricting the original
parameter interval, in particular to the smaller closed interval on
which fixed-window endpoint coverage is proved. -/
theorem DoubleChordStrip.sheet_chord_flats_on {R σ δ : ℝ} {E N : Set (Space 3)} {f : Space 3 → ℝ}
    {w : Space 3} {d : Sphere 3} {V : ℝ → Sphere 3} {c : Fin 10 → ℝ}
    (strip : DoubleChordStrip R σ δ E f w d V c) (cv : ConvexOn ℝ (ball 0 R) f)
    (inc : N ⊆ ball (0 : Space 3) R) {I : Set ℝ} (sub : I⊆Ioo (-δ) δ)
    (only : ∀ t ∈ I, ∀ z ∈ flatDirectionsOn (ball 0 R) f (w+t • d.val), ∃ u : ℝ, z=u • (V t).val)
    (η : ℝ×ℝ → ℝ) (graph : heightSheet N η = sweptStrip N I (fun t => w+t • d.val) (fun t => (V t).val)) :
    sheetChordFlats N f η := by
  intro y member
  rw [graph] at member
  obtain ⟨yin,t,ti,s,ys⟩ := member
  have unit : (V t).val≠0 := by intro e; simpa [e] using mem_sphere_zero_iff_norm.mp (V t).property
  refine ⟨(V t).val,unit,?_,?_⟩
  · intro z flat
    obtain ⟨r,rp,plus,minus,mid⟩ := flat
    have full : z ∈ flatDirectionsOn (ball 0 R) f y := ⟨r,rp,inc plus,inc minus,mid⟩
    have move := flat_at_chord_point_le_anchor cv (strip.extreme t (sub ti)).2 (V t) (strip.affine t (sub ti)) (t:=s)
      (ys ▸ inc yin)
    exact only t ti z (move (ys ▸ full))
  · intro u un
    rw [graph]
    exact ⟨un,t,ti,s+u,by rw [ys,add_smul]; abel⟩

/-- The strip-flat condition used by the signed-sheet obstruction, from
the rank-one flats of the extreme anchor points. -/
theorem DoubleChordStrip.sheet_chord_flats {R σ δ : ℝ} {E N : Set (Space 3)} {f : Space 3 → ℝ}
    {w : Space 3} {d : Sphere 3} {V : ℝ → Sphere 3} {c : Fin 10 → ℝ}
    (strip : DoubleChordStrip R σ δ E f w d V c) (cv : ConvexOn ℝ (ball 0 R) f)
    (inc : N ⊆ ball (0 : Space 3) R)
    (only : ∀ t ∈ Ioo (-δ) δ, ∀ z ∈ flatDirectionsOn (ball 0 R) f (w+t • d.val), ∃ u : ℝ, z=u • (V t).val)
    (η : ℝ×ℝ → ℝ) (graph : heightSheet N η = sweptStrip N (Ioo (-δ) δ) (fun t => w+t • d.val) (fun t => (V t).val)) :
    sheetChordFlats N f η := strip.sheet_chord_flats_on cv inc Subset.rfl only η graph

end AFEquality.Parabolic
