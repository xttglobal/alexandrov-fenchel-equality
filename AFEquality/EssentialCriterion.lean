/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.EssentialSegments
import AFEquality.Essentiality

namespace AFEquality

/-- Positivity of ordinary mixed volume is equivalent to the dimension bound
on the affine directions of every subcollection of compact convex bodies. -/
theorem mixedVolume_pos_iff_essentialCollection {m : ℕ} (D : Fin (m+1) → Body (m+1)) :
    0 < mixedVolume D ↔ EssentialCollection D := by
  refine ⟨essentialCollection_of_mixedVolume_pos D,fun h => ?_⟩
  obtain ⟨a,b,hab,hpos⟩ := positive_segments_of_essential D h
  exact hpos.trans_le (mixedVolume_monotone _ D hab)

end AFEquality
