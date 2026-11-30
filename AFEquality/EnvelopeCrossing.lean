/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.EnvelopeSections

/-! No crossing in the single ruling direction, and no vertical crossing,
for the contact sets of a boundary envelope. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric
open scoped Topology

theorem parabolicBox_subset_nhds {U : Set (Space 3)} (hU : U ∈ 𝓝 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r, 0 < r → r ≤ δ → parabolicBox r ⊆ U := by
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨min 1 (ε/4),lt_min zero_lt_one (by positivity),?_⟩
  intro r hr hh x hx
  have r1 := hh.trans (min_le_left ..)
  have re := hh.trans (min_le_right ..)
  have coord : ∀ j : Fin 3, |x j| ≤ 2*r := by
    intro j
    fin_cases j
    · exact hx.1.trans (by linarith)
    · exact hx.2.1.trans (by linarith)
    · exact hx.2.2.trans (by nlinarith [mul_le_mul_of_nonneg_left r1 hr.le])
  have sq (j : Fin 3) : x j ^ 2 ≤ (2*r)^2 := (sq_le_sq).mpr (by simpa [abs_of_nonneg (by positivity : 0 ≤ 2*r)] using coord j)
  apply sub
  rw [mem_ball,dist_zero_right]
  have norm := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_three] at norm
  nlinarith [sq 0,sq 1,sq 2,sq_pos_of_pos hr,mul_nonneg (show 0 ≤ ε-4*r by linarith) (show 0 ≤ ε+4*r by linarith)]

private theorem closed_side_from_interior {Z H D : Set (Space 3)} (hz : Convex ℝ Z) (hh : Convex ℝ H)
    (hd : IsClosed D) {x : Space 3} (hx : x ∈ Z ∩ interior H) (sub : Z ∩ interior H ⊆ D) :
    H ∩ Z ⊆ D := by
  intro y hy
  apply closure_minimal _ hd (segment_subset_closure_openSegment (right_mem_segment ℝ x y))
  intro z hz'
  exact sub ⟨hz.segment_subset hx.1 hy.2 (openSegment_subset_segment ℝ x y hz'),
    hh.openSegment_interior_closure_subset_interior hx.2 (subset_closure hy.1) hz'⟩

/-- The envelope crossing theorem for a single entry ruled in the second
coordinate. The hypotheses on flat chords refer only to the interior of
the hull. -/
theorem envelope_no_ruling_crossing {S Ω : Set (Space 3)} (hs : IsCompact S)
    (ho : IsOpen Ω) (hin : convexHull ℝ S ⊆ Ω) (origin : (0 : Space 3) ∈ interior (convexHull ℝ S))
    {φ : Space 3 → ℝ} (hf : ConvexOn ℝ Ω φ) (env : EqOn φ (boundaryEnvelope S φ) (convexHull ℝ S))
    {L : ℝ} (hL : 0 < L)
    (ends : ∀ y ∈ S, y ∈ symmetricFlatDirections φ 0 →
      y = EuclideanSpace.single (1 : Fin 3) (-2*L) ∨ y = EuclideanSpace.single (1 : Fin 3) (2*L))
    (ruling : ∀ a ∈ interior (convexHull ℝ S), ∀ b ∈ interior (convexHull ℝ S),
      ∀ s ∈ Ioo (0:ℝ) 1, height (chord s a b) = 0 →
        (∀ t ∈ Icc (0:ℝ) 1, φ (chord t a b) = (1-t)*φ a+t*φ b) → sameRuling a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r, 0 < r → r ≤ δ → ∀ p, ∀ x ∈ parabolicBox r, ∀ y ∈ parabolicBox r,
      x ∈ contactSet Ω φ p → y ∈ contactSet Ω φ p →
      (x 0 = -r → y 0 = r → False) ∧ (x 2 = -(2*r^2) → y 2 = 2*r^2 → False) := by
  let H := convexHull ℝ S
  have sec := envelope_ruling_sections hs ho hin hf env hL ends
  obtain ⟨ε,hε,small⟩ := parabolicBox_subset_nhds (sec.and (isOpen_interior.mem_nhds origin))
  refine ⟨min ε (L/128),lt_min hε (by positivity),?_⟩
  intro r hr hh p x bx y by' cx cy
  have incl := small r hr (hh.trans (min_le_left ..))
  obtain ⟨sx,ix⟩ := incl bx
  obtain ⟨sy,iy⟩ := incl by'
  let Z := H ∩ contactSet Ω φ p
  have cv : Convex ℝ Z := (convex_convexHull ℝ S).inter (convex_contactSet hf p)
  have cx' : x ∈ Z := ⟨interior_subset ix,cx⟩
  have cy' : y ∈ Z := ⟨interior_subset iy,cy⟩
  have side : (∀ z ∈ Z, 0 ≤ height z) ∨ (∀ z ∈ Z, height z ≤ 0) := by
    have cont : Continuous height := by unfold height; fun_prop
    rcases contact_one_side hf ruling p with above | below
    · left
      exact fun z hz => closed_side_from_interior (convex_contactSet hf p) (convex_convexHull ℝ S)
        (isClosed_le continuous_const cont) ⟨cx,ix⟩ (fun t ht => above t ht) hz
    · right
      exact fun z hz => closed_side_from_interior (convex_contactSet hf p) (convex_convexHull ℝ S)
        (isClosed_le cont continuous_const) ⟨cx,ix⟩ (fun t ht => below t ht) hz
  refine ⟨?_,fun hl hh => no_vertical_crossing hr side cx' cy' bx by' hl hh⟩
  intro left right
  obtain ⟨a,ha,b,hb,ac,bc,smallA,smallB,ex⟩ := sx p cx'
  obtain ⟨c,hc,d,hd,cc,dc,smallC,smallD,ey⟩ := sy p cy'
  have param (z : Space 3) (hz : z ∈ parabolicBox r) :
      (z 1+L)/(2*L) ∈ Icc (1/2-r/(2*L)) (1/2+r/(2*L)) := by
    obtain ⟨hn,hp⟩ := abs_le.mp hz.2.1
    constructor <;> field_simp [hL] <;> linarith
  apply no_lateral_crossing_of_sections cv side hL hr (hh.trans (min_le_right ..))
    (param x bx) (param y by') ha hb hc hd ac cc bc dc smallA smallB smallC smallD
  · rwa [ex]
  · rwa [ey]
  · rwa [ex]
  · rwa [ey]

end AFEquality.Parabolic
