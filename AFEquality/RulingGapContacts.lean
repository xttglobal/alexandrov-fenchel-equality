/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapWidth
import AFEquality.RuledSlopeCoordinates

/-! The contact classification for the double rulings.
Moving a contact to its ruling center uses affinity on that chord.
The transverse flat condition forces centers with a common slope to coincide. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter
open scoped Topology

/-- The restriction of the entry to each graph ruling in the ball is affine. -/
def affineOnDoubleRulings (N : Set (Space 3)) (F : Space 3 → ℝ) : Prop :=
  ∀ t : ℝ, ∃ a b : ℝ, ∀ c, gridPoint c t ∈ N → F (gridPoint c t) = a*c+b

private theorem grid_difference (c s t : ℝ) :
    gridPoint s t - gridPoint c t = (s-c) • ruling t := by
  ext j
  fin_cases j <;> simp [gridPoint,ruling,PiLp.sub_apply,PiLp.smul_apply] <;> ring

theorem contact_on_entire_double_ruling {Ω N : Set (Space 3)} {F : Space 3 → ℝ}
    (op : IsOpen N) (inc : N ⊆ Ω) (aff : affineOnDoubleRulings N F)
    {c t : ℝ} (cn : gridPoint c t ∈ N) {p : RuledSlope} (hp : p ∈ subgradOn Ω F (gridPoint c t))
    {s : ℝ} (sn : gridPoint s t ∈ N) : gridPoint s t ∈ contactSet Ω F p := by
  obtain ⟨a,b,line⟩ := aff t
  have continuity : Continuous (fun z : ℝ => gridPoint z t) := by unfold gridPoint xyz; fun_prop
  obtain ⟨ε,positive,inside⟩ := Metric.mem_nhds_iff.mp ((op.preimage continuity).mem_nhds cn)
  have inequality (d : ℝ) (dn : gridPoint d t ∈ N) : (d-c)*p (ruling t) ≤ (d-c)*a := by
    have lower := hp _ (inc dn)
    rw [line _ dn,line _ cn,grid_difference,map_smul,smul_eq_mul] at lower
    linarith
  have plus : c+ε/2 ∈ ball c ε := by
    rw [mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos (by positivity)]
    linarith
  have minus : c-ε/2 ∈ ball c ε := by
    rw [mem_ball,Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_of_pos (by positivity)]
    linarith
  have pos := inequality _ (inside plus)
  have neg := inequality _ (inside minus)
  rw [add_sub_cancel_left] at pos
  rw [sub_sub_cancel_left] at neg
  have derivative : p (ruling t) = a := by
    rw [neg_mul,neg_mul,neg_le_neg_iff] at neg
    exact le_antisymm ((mul_le_mul_iff_right₀ (by positivity : 0 < ε/2)).mp pos)
      ((mul_le_mul_iff_right₀ (by positivity : 0 < ε/2)).mp neg)
  have move := congrArg p (grid_difference c s t)
  simp only [map_sub,map_smul,smul_eq_mul,derivative] at move
  refine ⟨inc sn,fun z hz => ?_⟩
  have lower := hp z hz
  rw [line _ cn,map_sub] at lower
  rw [line _ sn,map_sub]
  linarith

/-- Projecting a graph point to the center of its ruling stays in a ball
with center zero. This also holds for points away from the graph. -/
theorem grid_center_mem_ball {R : ℝ} {y : Space 3} (hy : y ∈ ball (0 : Space 3) R) :
    gridPoint 0 (y 1) ∈ ball (0 : Space 3) R := by
  have center : gridPoint 0 (y 1) = PiLp.single 2 (1 : Fin 3) (y 1) := by
    ext j
    fin_cases j <;> simp [gridPoint,PiLp.single_apply]
  rw [mem_ball_zero_iff,center,PiLp.norm_single]
  exact (PiLp.norm_apply_le y 1).trans_lt (mem_ball_zero_iff.mp hy)

/-- The contact classification on the whole ball, including graph
contacts outside the finite window used to build the separator. -/
theorem only_contact_ruling_of_flats {Ω : Set (Space 3)} {F : Space 3 → ℝ} {R t : ℝ}
    (hf : ConvexOn ℝ Ω F) (inc : ball (0 : Space 3) R ⊆ Ω)
    (aff : affineOnDoubleRulings (ball (0 : Space 3) R) F)
    (flat : doubleRulingFlats (ball (0 : Space 3) R) F)
    (center : gridPoint 0 t ∈ ball (0 : Space 3) R) {p : RuledSlope}
    (pt : p ∈ subgradOn Ω F (gridPoint 0 t)) {y : Space 3} (yn : y ∈ ball (0 : Space 3) R)
    (yc : y ∈ contactSet Ω F p) (level : height y = 0) : y 1 = t := by
  have grid : gridPoint (y 0) (y 1) = y := by
    ext i
    fin_cases i <;> simp [gridPoint]
    exact (sub_eq_zero.mp level).symm
  have c' := grid_center_mem_ball yn
  have other := contact_on_entire_double_ruling isOpen_ball inc aff (grid.symm ▸ yn) (grid.symm ▸ yc.2) c'
  have cv := convex_ball (0 : Space 3) R
  let s : ℝ := 1/2
  have middle : chord s (gridPoint 0 (y 1)) (gridPoint 0 t) ∈ ball 0 R :=
    cv c' center (by norm_num [s]) (by norm_num [s]) (by ring)
  have onQ : height (chord s (gridPoint 0 (y 1)) (gridPoint 0 t))=0 := by
    rw [height_chord]
    simp [height,gridPoint]
  have same := second_eq_at_graph_contact hf flat other ⟨inc center,pt⟩
    (by constructor <;> norm_num [s] : s ∈ Ioo (0:ℝ) 1) middle onQ
  simpa [gridPoint] using same

end AFEquality.Parabolic
