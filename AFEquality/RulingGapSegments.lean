/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapContacts
import Mathlib.Topology.MetricSpace.Thickening

/-! The limiting-segment argument for the compact separation, and its
uniform form. Contacts are tested at a fixed positive length on both
sides for one entry, and on one side for all three entries. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric
open scoped Topology

/-- The direction prescribed by the two ruling families at a graph point.
Entry zero is the odd entry. -/
def graphRulingDirection (i : Fin 3) (x v : Space 3) : Prop :=
  if i = 0 then v 0 = 0 ∧ v 2 = x 0*v 1 else v 1 = 0 ∧ v 2 = x 1*v 0

theorem ruling_direction_stays_on_graph {i : Fin 3} {x v : Space 3}
    (level : height x = 0) (d : graphRulingDirection i x v) (t : ℝ) :
    height (x+t • v) = 0 := by
  change x 2-x 0*x 1 = 0 at level
  simp only [height,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  unfold graphRulingDirection at d
  split at d <;> obtain ⟨h,h'⟩ := d <;> rw [h',h] <;> nlinarith

/-- The four points in the compact domain on which the limiting affine
identities are evaluated. -/
def segmentTestPoints (C : Set (Space 3)) (δ : ℝ) (x v : Space 3) : Prop :=
  x ∈ C ∧ x-δ • v ∈ C ∧ x+δ • v ∈ C ∧ x+(δ/2) • v ∈ C

def segmentFlatTest (F : Fin 3 → Space 3 → ℝ) (i : Fin 3) (δ : ℝ) (x v : Space 3) : Prop :=
  F i (x+δ • v) + F i (x-δ • v) = 2*F i x ∧
  ∀ j, F j x + F j (x+δ • v) = 2*F j (x+(δ/2) • v)

def longSegmentCenters (C : Set (Space 3)) (F : Fin 3 → Space 3 → ℝ) (i : Fin 3) (δ : ℝ) :=
  {x | ∃ v : Sphere 3, segmentTestPoints C δ x v.val ∧ segmentFlatTest F i δ x v.val}

theorem closed_longSegmentCenters {C : Set (Space 3)} (hc : IsClosed C)
    {F : Fin 3 → Space 3 → ℝ} (cont : ∀ i, ContinuousOn (F i) C) (i : Fin 3) (δ : ℝ) :
    IsClosed (longSegmentCenters C F i δ) := by
  apply isSeqClosed_iff_isClosed.mp
  intro X x allX limit
  choose v tests flat using allX
  obtain ⟨v₀,_,k,mono,cv⟩ := (isCompact_univ : IsCompact (univ : Set (Sphere 3))).tendsto_subseq
    (x := v) (fun _ => mem_univ _)
  have cx := limit.comp mono.tendsto_atTop
  have dv := continuous_subtype_val.continuousAt.tendsto.comp cv
  have plus := cx.add (dv.const_smul δ)
  have minus := cx.sub (dv.const_smul δ)
  have mid := cx.add (dv.const_smul (δ/2))
  have test : segmentTestPoints C δ x v₀.val :=
    ⟨hc.isSeqClosed (fun n => (tests (k n)).1) cx,
     hc.isSeqClosed (fun n => (tests (k n)).2.1) minus,
     hc.isSeqClosed (fun n => (tests (k n)).2.2.1) plus,
     hc.isSeqClosed (fun n => (tests (k n)).2.2.2) mid⟩
  have eval {Z : ℕ → Space 3} {z : Space 3} (j : Fin 3) (ok : z ∈ C) (seq : ∀ n, Z n ∈ C)
      (lim : Tendsto Z atTop (𝓝 z)) : Tendsto (fun n => F j (Z n)) atTop (𝓝 (F j z)) :=
    (cont j z ok).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨lim,Eventually.of_forall seq⟩)
  have h₀ (j) := eval j test.1 (fun n => (tests (k n)).1) cx
  have h₁ (j) := eval j test.2.1 (fun n => (tests (k n)).2.1) minus
  have h₂ (j) := eval j test.2.2.1 (fun n => (tests (k n)).2.2.1) plus
  have h₃ (j) := eval j test.2.2.2 (fun n => (tests (k n)).2.2.2) mid
  exact ⟨v₀,test,tendsto_nhds_unique_of_eventuallyEq ((h₂ i).add (h₁ i)) ((h₀ i).const_mul 2)
      (Eventually.of_forall fun n => (flat (k n)).1),
    fun j => tendsto_nhds_unique_of_eventuallyEq ((h₀ j).add (h₂ j)) ((h₃ j).const_mul 2)
      (Eventually.of_forall fun n => (flat (k n)).2 j)⟩

private theorem unit_directions_at_piece {C N : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ}
    (rule : ∀ i z, z ∈ N → height z = 0 → ∀ v ∈ flatDirectionsOn C (F i) z, graphRulingDirection i z v)
    {x : Space 3} (xin : x ∈ N) (level : height x = 0) {v : Sphere 3} {δ : ℝ} (pos : 0 < δ)
    (domain : segmentTestPoints C δ x v.val) (inside : x+(δ/2) • v.val ∈ N) (i : Fin 3) (test : segmentFlatTest F i δ x v.val) : False := by
  let q := x+(δ/2) • v.val
  have atBase := rule i x xin level v.val ⟨δ,pos,domain.2.2.1,domain.2.1,test.1⟩
  have onQ : height q = 0 := ruling_direction_stays_on_graph level atBase _
  have plus : q+(δ/2) • v.val=x+δ • v.val := by dsimp [q]; module
  have minus : q-(δ/2) • v.val=x := by dsimp [q]; abel
  have both (j) : graphRulingDirection j q v.val := by
    apply rule j q inside onQ
    refine ⟨δ/2,half_pos pos,plus.symm ▸ domain.2.2.1,minus.symm ▸ domain.1,?_⟩
    rw [plus,minus,add_comm]
    exact test.2 j
  have odd : v.val 0=0 ∧ v.val 2=q 0*v.val 1 := by simpa [graphRulingDirection] using both 0
  have even : v.val 1=0 ∧ v.val 2=q 1*v.val 0 := by simpa [graphRulingDirection] using both 1
  have vertical : v.val 2 = 0 := odd.2.trans (by rw [even.1,mul_zero])
  have zero : v.val=0 := by
    ext j
    change v.val j = 0
    fin_cases j
    · exact odd.1
    · exact even.1
    · exact vertical
  have unit := mem_sphere_zero_iff_norm.mp v.property
  simp [zero] at unit

/-- The compact separation, at fixed tested length. The
limiting chord has the direction of its supporting entry. Its forward
midpoint is therefore on the graph, where its common affine direction
would have to belong to both transverse ruling families. -/
theorem compact_piece_avoids_longSegmentCenters {C N K : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ}
    (hc : IsClosed C) (cont : ∀ i, ContinuousOn (F i) C) (compact : IsCompact K)
    (piece : ∀ x ∈ K, x ∈ N ∧ height x = 0)
    (rule : ∀ i z, z ∈ N → height z = 0 → ∀ v ∈ flatDirectionsOn C (F i) z, graphRulingDirection i z v)
    {δ : ℝ} (pos : 0 < δ) (buffer : ∀ x ∈ K, closedBall x (δ/2) ⊆ N) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ thickening ρ K, ∀ i, x ∉ longSegmentCenters C F i δ := by
  let bad := ⋃ i : Fin 3, longSegmentCenters C F i δ
  have closed : IsClosed bad := isClosed_iUnion_of_finite (fun i => closed_longSegmentCenters hc cont i δ)
  have sub : K ⊆ badᶜ := by
    intro x xk member
    obtain ⟨i,v,domain,test⟩ := mem_iUnion.mp member
    have near : x+(δ/2) • v.val ∈ closedBall x (δ/2) := by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        abs_of_pos (half_pos pos),mem_sphere_zero_iff_norm.mp v.property,mul_one]
    exact unit_directions_at_piece rule (piece x xk).1 (piece x xk).2 pos domain (buffer x xk near) i test
  obtain ⟨ρ,positive,sep⟩ := compact.exists_thickening_subset_open closed.isOpen_compl sub
  exact ⟨ρ,positive,fun _ near i inc => sep near (mem_iUnion_of_mem i inc)⟩

/-- The compact form of the exclusion from the pointwise form, including the empty
off-quadric set. -/
theorem compact_extreme_exclusion_of_pointwise {K E Q : Set (Space 3)} (compact : IsCompact K)
    (excluded : ∀ b ∈ K, b ∉ closure (E \ Q)) :
    ∃ ρ : ℝ, 0 < ρ ∧ E ∩ thickening ρ K ⊆ Q := by
  obtain ⟨ρ,pos,avoid⟩ := compact.exists_thickening_subset_open isClosed_closure.isOpen_compl excluded
  exact ⟨ρ,pos,fun _ ⟨e,near⟩ => by by_contra h; exact avoid near (subset_closure ⟨e,h⟩)⟩

end AFEquality.Parabolic
