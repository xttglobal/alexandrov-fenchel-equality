/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.OneEndedRibbonGeometry
import Mathlib.Topology.Order.IntermediateValue

/-! A closed, bounded family of planar line slopes with nonempty convex
fibers over a compact interval covers the intermediate horizontal coordinates.
This supplies the disk in the aligned-flat argument without enumerating gaps. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module

/-- Intermediate values for a continuous function on a compact family
whose projection is connected and whose vertical fibers are intervals. -/
theorem compact_interval_sweep {G : Set (ℝ × ℝ)} (comp : IsCompact G) {I : Set ℝ}
    (base : IsPreconnected I) (range : Prod.fst '' G=I)
    (interval : ∀ s ∈ I, Convex ℝ {b : ℝ | (s,b) ∈ G}) (h : ℝ × ℝ → ℝ) (cont : Continuous h)
    {l r : ℝ × ℝ} (left : l ∈ G) (right : r ∈ G) {b : ℝ} (lo : h l ≤ b) (hi : b ≤ h r) :
    ∃ z ∈ G, h z=b := by
  let low := G ∩ {z | h z ≤ b}
  let high := G ∩ {z | b ≤ h z}
  let L := Prod.fst '' low
  let U := Prod.fst '' high
  have cl : IsClosed L := ((comp.inter_right (isClosed_le cont continuous_const)).image continuous_fst).isClosed
  have cu : IsClosed U := ((comp.inter_right (isClosed_le continuous_const cont)).image continuous_fst).isClosed
  have inc : I ⊆ L ∪ U := by
    rw [← range]; rintro _ ⟨z,hz,rfl⟩
    rcases le_total (h z) b with l | r
    · exact Or.inl ⟨z,⟨hz,l⟩,rfl⟩
    · exact Or.inr ⟨z,⟨hz,r⟩,rfl⟩
  obtain ⟨s,hs,⟨⟨s₁,u⟩,⟨gu,lu⟩,eu⟩,⟨⟨s₂,v⟩,⟨gv,hv⟩,ev⟩⟩ := isPreconnected_closed_iff.mp base L U cl cu inc
    ⟨l.1,range ▸ mem_image_of_mem _ left,l,⟨left,lo⟩,rfl⟩
    ⟨r.1,range ▸ mem_image_of_mem _ right,r,⟨right,hi⟩,rfl⟩
  dsimp only at eu ev
  subst s₁
  subst s₂
  have continuousSlice : Continuous (fun t : ℝ => h (s,t)) := by fun_prop
  obtain ⟨w,gw,eq⟩ := (interval s hs).isPreconnected.intermediate_value gu gv continuousSlice.continuousOn
    (show b ∈ Icc _ _ from ⟨lu,hv⟩)
  exact ⟨(s,w),gw,eq⟩

/-- Common midpoint equalities form a convex set of displacement vectors.
The proof uses a fixed supporting covector at the center. -/
theorem convex_midpoint_offsets {f : Space 3 → ℝ} (hf : ConvexOn ℝ univ f) (x : Space 3) :
    Convex ℝ {v | f (x+v)+f (x-v)=2*f x} := by
  obtain ⟨p,hp⟩ := subgradOn_nonempty isOpen_univ hf (mem_univ x)
  have xc : x ∈ contactSet univ f p := ⟨trivial,hp⟩
  have cv := convex_contactSet hf p
  intro u hu v hv a b ha hb one
  have h1 := gap_contact_symmetric xc (mem_univ _) (mem_univ _) hu
  have h2 := gap_contact_symmetric xc (mem_univ _) (mem_univ _) hv
  have plus := cv h1.1 h2.1 ha hb one
  have minus := cv h1.2 h2.2 ha hb one
  have add : a • (x+u)+b • (x+v)=x+(a • u+b • v) := by
    calc _ = (a+b) • x+(a • u+b • v) := by module
         _ = _ := by rw [one,one_smul]
  have sub : a • (x-u)+b • (x-v)=x-(a • u+b • v) := by
    calc _ = (a+b) • x-(a • u+b • v) := by module
         _ = _ := by rw [one,one_smul]
  rw [add] at plus
  rw [sub] at minus
  have e₁ := contact_intercept plus xc
  have e₂ := contact_intercept minus xc
  simp only [map_add,map_sub] at e₁ e₂
  change f (x+(a • u+b • v))+f (x-(a • u+b • v))=2*f x
  linarith

end AFEquality.Parabolic
