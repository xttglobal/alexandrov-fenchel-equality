/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.TransportLimit
import AFEquality.FrozenTrace

/-! The kernel claim of §2 of the paper for compact convex reference bodies with polytopal
maximal blocks. -/

noncomputable section
namespace AFEquality.SubspaceProduct

/-- The kernel claim for polytopal blocks. For a critical reference tuple
with polytopal entries in each maximal critical set, a signed support
difference whose mixed area measure vanishes agrees on the canonical
ball-reference support with a translation plus one balanced support
difference from each maximal block. -/
theorem theoremE {k : ℕ} (C : Fin k → Body (k+2)) (hc : CriticalCollection C)
    (poly : ∀ (I : BlockIndex C) j, j ∈ I.val → IsPolytope (C j))
    (X Y : Body (k+2))
    (null : (mixedAreaMeasure (Fin.cons X C)).toMeasure = (mixedAreaMeasure (Fin.cons Y C)).toMeasure) :
    SignedBlockDecomposition C X Y := by
  cases k with
  | zero => exact (critical_polytopal_area_iff_signed_blocks C hc (fun j => j.elim0) X Y).mp null
  | succ m =>
    obtain ⟨V,laws⟩ := exists_frozen_trace_space C hc poly
    letI : FiniteDimensional ℝ V := laws.finite
    obtain ⟨r,on⟩ := transport_polytopal_radical C hc V laws.faithful (fun Q pQ spans fix P T _ _ =>
      laws.transfer Q spans (fun I j hj => fix j (poly I j hj)) pQ P T) X Y null
    obtain ⟨s,g,rep⟩ := laws.representation r
    exact ⟨s,g,fun u hu => (on hu).trans (rep u)⟩

end AFEquality.SubspaceProduct
