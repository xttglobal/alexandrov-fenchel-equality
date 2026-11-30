/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapWidth
import Mathlib.Analysis.Convex.Topology

/-! Confinement of supporting contacts by a sequence of ruled sheets.
Functions on the horizontal plane are pulled back by the first two coordinates. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter
open scoped Topology
variable {Ω N : Set (Space 3)} {f : Space 3 → ℝ}

def sheetProjection (x : Space 3) : ℝ × ℝ := (x 0,x 1)

def heightSheet (N : Set (Space 3)) (η : ℝ × ℝ → ℝ) : Set (Space 3) :=
  {x ∈ N | height x = η (sheetProjection x)}

/-- At a sheet point the two-sided flat directions all lie in one line,
whose intersection with the window lies on the same sheet. -/
def sheetChordFlats (N : Set (Space 3)) (f : Space 3 → ℝ) (η : ℝ × ℝ → ℝ) : Prop :=
  ∀ w ∈ heightSheet N η, ∃ v : Space 3, v ≠ 0 ∧
    (∀ d ∈ flatDirectionsOn N f w, ∃ c : ℝ, d = c • v) ∧
    (∀ c : ℝ, w+c • v ∈ N → w+c • v ∈ heightSheet N η)

private theorem contact_chord_direction (hc : ConvexOn ℝ Ω f) (cv : Convex ℝ N)
    {p : Space 3 →L[ℝ] ℝ} {x y : Space 3} (hx : x ∈ contactSet Ω f p ∩ N) (hy : y ∈ contactSet Ω f p ∩ N)
    {l : ℝ} (hl : l ∈ Ioo (0:ℝ) 1) : y-x ∈ flatDirectionsOn N f (chord l x y) := by
  let t := min l (1-l)
  have ht : 0<t := lt_min hl.1 (sub_pos.mpr hl.2)
  have a : t ≤ l := min_le_left _ _
  have b : t ≤ 1-l := min_le_right _ _
  have point (k : ℝ) (low : 0≤k) (high : k≤1) : chord k x y ∈ contactSet Ω f p ∩ N :=
    ((convex_contactSet hc p).inter cv) hx hy (sub_nonneg.mpr high) low (sub_add_cancel _ _)
  have right := point (l+t) (by linarith) (by linarith)
  have left := point (l-t) (by linarith) (by linarith)
  have mid := point l hl.1.le hl.2.le
  have plus : chord (l+t) x y = chord l x y+t • (y-x) := by unfold chord; module
  have minus : chord (l-t) x y = chord l x y-t • (y-x) := by unfold chord; module
  rw [plus] at right
  rw [minus] at left
  have hp := contact_intercept right.1 mid.1
  have hm := contact_intercept left.1 mid.1
  simp only [map_add,map_sub] at hp hm
  exact ⟨t,ht,right.2,left.2,by linarith⟩

/-- A contact segment cannot cross a single sheet. -/
theorem contact_below_heightSheet (hc : ConvexOn ℝ Ω f) (cv : Convex ℝ N)
    {η : ℝ × ℝ → ℝ} (cont : ContinuousOn η (sheetProjection '' N)) (ruled : sheetChordFlats N f η)
    {p : Space 3 →L[ℝ] ℝ} {x y : Space 3} (hx : x ∈ contactSet Ω f p ∩ N)
    (hy : y ∈ contactSet Ω f p ∩ N) (below : height x < η (sheetProjection x)) :
    height y ≤ η (sheetProjection y) := by
  by_contra! above
  let γ (l : ℝ) := chord l x y
  have inN {l : ℝ} (h : l ∈ Icc (0:ℝ) 1) : γ l ∈ N :=
    cv hx.2 hy.2 (sub_nonneg.mpr h.2) h.1 (sub_add_cancel 1 l)
  have cg : Continuous γ := by unfold γ chord; fun_prop
  have cp : Continuous sheetProjection := (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)
  have ch : Continuous height := by unfold height; fun_prop
  let d (l : ℝ) := height (γ l)-η (sheetProjection (γ l))
  have cd : ContinuousOn d (Icc 0 1) := ((ch.comp cg).continuousOn).sub
    (cont.comp (cp.comp cg).continuousOn (fun _ h => mem_image_of_mem _ (inN h)))
  have zl : d 0 < 0 := by simpa [d,γ,chord] using sub_neg.mpr below
  have zr : 0 < d 1 := by simpa [d,γ,chord] using sub_pos.mpr above
  obtain ⟨l,hl,hzero⟩ := intermediate_value_Ioo zero_le_one cd (show (0:ℝ) ∈ Ioo (d 0) (d 1) from ⟨zl,zr⟩)
  have hs : γ l ∈ heightSheet N η := ⟨inN (Ioo_subset_Icc_self hl),sub_eq_zero.mp hzero⟩
  obtain ⟨v,_,dirs,line⟩ := ruled _ hs
  obtain ⟨c,e⟩ := dirs _ (contact_chord_direction hc cv hx hy hl)
  have eq : γ l+(-l*c) • v = x := by rw [← smul_smul,← e]; dsimp [γ,chord]; module
  have member : x ∈ heightSheet N η := eq ▸ line (-l*c) (eq.symm ▸ hx.2)
  exact below.ne member.2

/-- The full contact in the open window lies between the quadric and the
chosen sheet. Sheets below the base point give strict positivity. -/
theorem contact_confined_by_sheets (hc : ConvexOn ℝ Ω f) (cv : Convex ℝ N)
    (η : ℕ → ℝ × ℝ → ℝ) (cont : ∀ n, ContinuousOn (η n) (sheetProjection '' N))
    (ruled : ∀ n, sheetChordFlats N f (η n))
    (positive : ∀ n x, x ∈ N → 0 < η n (sheetProjection x))
    (shrinks : ∀ x ∈ N, Tendsto (fun n => η n (sheetProjection x)) atTop (𝓝 0))
    {p : Space 3 →L[ℝ] ℝ} {x : Space 3} (hx : x ∈ contactSet Ω f p ∩ N) {n : ℕ}
    (pos : 0 < height x) (below : height x < η n (sheetProjection x)) :
    ∀ y ∈ contactSet Ω f p ∩ N, 0 < height y ∧ height y ≤ η n (sheetProjection y) := by
  intro y hy
  refine ⟨?_,contact_below_heightSheet hc cv (cont n) (ruled n) hx hy below⟩
  by_contra! nn
  obtain ⟨m,small⟩ := ((shrinks x hx.2).eventually_lt_const pos).exists
  exact small.not_ge (contact_below_heightSheet hc cv (cont m) (ruled m) hy hx
    (nn.trans_lt (positive m y hy.2)))

/-- Closed-window form of the confinement, including boundary contacts. -/
theorem closed_contact_confined_by_sheets (hc : ConvexOn ℝ Ω f) (cv : Convex ℝ N) (op : IsOpen N)
    (η : ℕ → ℝ × ℝ → ℝ) (cont : ∀ n, ContinuousOn (η n) (sheetProjection '' N))
    (ruled : ∀ n, sheetChordFlats N f (η n))
    (positive : ∀ n x, x ∈ N → 0 < η n (sheetProjection x))
    (shrinks : ∀ x ∈ N, Tendsto (fun n => η n (sheetProjection x)) atTop (𝓝 0))
    {p : Space 3 →L[ℝ] ℝ} {x : Space 3} (hx : x ∈ contactSet Ω f p ∩ N) {n : ℕ}
    (pos : 0 < height x) (below : height x < η n (sheetProjection x)) {H : ℝ}
    (bound : ∀ y ∈ N, η n (sheetProjection y) ≤ H) :
    ∀ y ∈ contactSet Ω f p ∩ closure N, height y ∈ Icc 0 H := by
  intro y hy
  have c : Continuous height := by unfold height; fun_prop
  apply closure_minimal (t := height ⁻¹' Icc 0 H) _ (isClosed_Icc.preimage c)
    (segment_subset_closure_openSegment (right_mem_segment ℝ x y))
  intro z hz
  have zn : z ∈ N := interior_subset (cv.openSegment_interior_closure_subset_interior (op.interior_eq.symm ▸ hx.2) hy.2 hz)
  have zc := (convex_contactSet hc p).openSegment_subset hx.1 hy.1 hz
  have h := contact_confined_by_sheets hc cv η cont ruled positive shrinks hx pos below z ⟨zc,zn⟩
  exact ⟨h.1.le,h.2.trans (bound z zn)⟩

end AFEquality.Parabolic
