/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NullExtremeInteriorCommonPatch

/-! Reduce empty interior in any original null ball to excluding an adapted
simultaneous chord patch. Translation, rotation and permutation preserve the
functions and the original-domain flat directions. -/

noncomputable section
namespace AFEquality.NullExtremeInterior
open Set Metric Filter Parabolic RuledQuadric
open scoped Topology

theorem empty_interior_of_no_common_patch
    (exclude : ∀ {Ω F a R} {S : GapNullBall Ω F a R} {σ : Equiv.Perm (Fin 3)}, CommonPatch S σ → False)
    {Ω F a R} (S : GapNullBall Ω F a R) :
    interior ({x | extremeOn Ω F x} ∩ ball a R)=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x h
  have mem := interior_subset h
  have near := isOpen_interior.mem_nhds h
  obtain ⟨A,nh⟩ := frame_transverse_to_all S mem.2 mem.1
  let e := gapPageFrame x A
  have origin : e 0=x := by simp [e]
  have hx : (0 : Space 3) ∈ ball (e.symm a) R := by
    have dist := e.dist_map 0 (e.symm a)
    simpa [mem_ball,←dist,origin] using mem.2
  have data := S.in_frame e
  have ne : ∀ᶠ z in 𝓝 (0 : Space 3), extremeOn (e ⁻¹' Ω) (fun j => F j ∘ e) z := by
    have lim : Tendsto e (𝓝 0) (𝓝 x) := origin ▸ e.continuous.continuousAt
    filter_upwards [lim near] with z hz
    have mem := interior_subset hz
    exact (data.2 z (S.contains (ball_subset_closedBall mem.2))).mpr mem.1
  obtain ⟨σ,⟨C⟩⟩ := exists_commonPatch data.1 hx ne nh
  exact exclude C

end AFEquality.NullExtremeInterior
