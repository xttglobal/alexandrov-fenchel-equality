/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledQuadricSplitForm
import AFEquality.RuledQuadricRulings
import AFEquality.RuledQuadricFlatTransport
import AFEquality.RuledQuadricNullChart

/-! Normalization of an open extreme quadric patch together with its convex
triple and its mixed Monge–Ampère nullity. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Set Metric Filter Parabolic
open scoped Topology

/-- At a marked point of a relatively open extreme quadric patch there is
a centered null ball of convex perspectives. Its extreme points are exactly
the transported old extreme points, and it contains an open grid square of them. -/
theorem normal_form_on_extreme_quadric {Ω D O : Set (Space 3)}
    (ho : IsOpen Ω) (hd : IsOpen D) (comp : IsCompact (closure D)) (inc : closure D ⊆ Ω)
    (op : IsOpen O) (sub : O ⊆ D) (F : Fin 3 → Space 3 → ℝ) (hf : ∀ j, ConvexOn ℝ Ω (F j))
    (zero : mixedMongeAmpereMass Ω D F=0)
    (A : Transformation) (a : Space 3) (ha : a ∈ O) (qa : splitForm (A (a,1))=0)
    (patch : ∀ y ∈ O, splitForm (A (y,1))=0 → extremeOn Ω F y) :
    ∃ (M : Transformation) (R r : ℝ), 0<R ∧ 0<r ∧ chart M a=0 ∧ weight M a=1 ∧
      ball 0 R ⊆ domain M.symm ∧ MapsTo (chart M.symm) (ball 0 R) O ∧
      (∀ j, ConvexOn ℝ (ball 0 R) (perspective M.symm (F j))) ∧
      mixedMongeAmpereMass (ball 0 R) (ball 0 R) (fun j => perspective M.symm (F j))=0 ∧
      (∀ y ∈ ball 0 R, extremeOn (ball 0 R) (fun j => perspective M.symm (F j)) y ↔
        extremeOn Ω F (chart M.symm y)) ∧
      (∀ y ∈ ball 0 R, height y=0 ↔ splitForm (A (chart M.symm y,1))=0) ∧
      ∀ s t : ℝ, |s|<r → |t|<r → gridPoint s t ∈ ball 0 (R/4) ∧
        extremeOn (ball 0 R) (fun j => perspective M.symm (F j)) (gridPoint s t) := by
  obtain ⟨M,L,c,hL,hc,pos,w,atA,eq⟩ := normal_form_at_split A a qa
  let V := O ∩ ball a L
  have vopen : IsOpen V := op.inter isOpen_ball
  have vp : V ⊆ domain M := fun _ h => pos h.2
  have near : 0 ∈ chart M '' V := ⟨a,⟨ha,mem_ball_self hL⟩,atA⟩
  obtain ⟨R,hR,within⟩ := isOpen_iff.mp (open_image_chart M vp vopen) 0 near
  have image (y) (hy : y ∈ ball 0 R) : y ∈ domain M.symm ∧ chart M.symm y ∈ V := by
    have mem := within hy
    rwa [image_chart M vp] at mem
  have pp : ball 0 R ⊆ domain M.symm := fun y hy => (image y hy).1
  have into : MapsTo (chart M.symm) (ball 0 R) O := fun y hy => (image y hy).2.1
  have intoD := into.mono_right sub
  have intoΩ := intoD.mono_right (subset_closure.trans inc)
  have cv := convex_ball (0 : Space 3) R
  have ext (y) (hy : y ∈ ball 0 R) := extreme_perspective_iff M.symm isOpen_ball ho cv (hf 0).1
    pp intoΩ hy F hf
  have graph (y) (hy : y ∈ ball 0 R) : height y=0 ↔ splitForm (A (chart M.symm y,1))=0 := by
    obtain ⟨hy',_,hx⟩ := image y hy
    have e := eq _ hx
    rw [show chart M (chart M.symm y)=y from chart_inverse M.symm (ne_of_gt hy')] at e
    rw [e,div_eq_zero_iff,mul_eq_zero]
    have hp : weight M (chart M.symm y) ≠ 0 := ne_of_gt (pos hx)
    simp [hc.ne',hp]
  obtain ⟨r,hr,square⟩ := grid_square isOpen_ball (mem_ball_self (show 0<R/4 by positivity))
  refine ⟨M,R,r,hR,hr,atA,w,pp,into,fun j => convexOn_perspective M.symm cv pp intoΩ (hf j),
    perspective_null M.symm ho isOpen_ball hd isOpen_ball cv comp inc ⟨a,sub ha⟩ Subset.rfl
      pp intoΩ intoD F hf zero,ext,graph,?_⟩
  intro s t hs ht
  have small := square s t hs ht
  have big : gridPoint s t ∈ ball (0 : Space 3) R := ball_subset_ball (by linarith) small
  exact ⟨small,(ext _ big).mpr (patch _ (into big) ((graph _ big).mp (by simp [height,gridPoint])))⟩

end AFEquality.RuledQuadric

