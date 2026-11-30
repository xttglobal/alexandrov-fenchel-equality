/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SupercriticalProjection
import AFEquality.VertexDeletion

noncomputable section
namespace AFEquality
open Set
variable {m n k : ℕ}

/-- Projecting a supercritical tuple along any line preserves criticality. -/
theorem SupercriticalCollection.critical_project (C : Fin k → Body (n+1))
    (sc : SupercriticalCollection C) (u : Sphere (n+1)) :
    CriticalCollection (fun j => linearImage (tangentCoordinates u) (C j)) := by
  intro I hi
  have old := sc I hi
  change I.card+2 ≤ Module.finrank ℝ (collectionSpan C I) at old
  change I.card+1 ≤ Module.finrank ℝ (collectionSpan (fun j => linearImage (tangentCoordinates u) (C j)) I)
  rw [← collectionSpan_linearImage]
  have loss := projected_rank_loss u (collectionSpan C I)
  split_ifs at loss <;> omega

/-- Duplicating the first member of a supercritical tuple and projecting
along any line produces a positive mixed volume in the lower dimension. -/
theorem SupercriticalCollection.positive_projected_comparison {H : Body (m+3)} {D : Fin m → Body (m+3)}
    (sc : SupercriticalCollection (Fin.cons H D)) (u : Sphere (m+3)) :
    0 < afVolume (linearImage (tangentCoordinates u) H) (linearImage (tangentCoordinates u) H)
      (fun i => linearImage (tangentCoordinates u) (D i)) := by
  let E : Fin (m+1) → Body (m+3) := Fin.cons H D
  let π := linearImage (tangentCoordinates u)
  have proj : (fun i => π (E i)) = Fin.cons (π H) (fun j => π (D j)) :=
    funext (fun i => Fin.cases rfl (fun _ => rfl) i)
  have crit := SupercriticalCollection.critical_project E sc u
  have ess := essential_duplicate_of_critical (fun i => π (E i)) crit 0
  change EssentialCollection (Fin.cons (π H) (fun i => π (E i))) at ess
  rw [proj] at ess
  exact (mixedVolume_pos_iff_essentialCollection _).mpr ess

end AFEquality
