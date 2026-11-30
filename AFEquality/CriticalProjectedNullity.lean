/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CenteredProjection
import AFEquality.IsotropicKernel
import AFEquality.CriticalProjectionStructure

noncomputable section
namespace AFEquality
open Set FacetMatrix.SimpleFacetChart
variable {n k m : ℕ}

theorem CriticalCollection.essential_project (C : Fin k → Body (n+1)) (hc : CriticalCollection C)
    (u : Sphere (n+1)) : EssentialCollection (fun j => linearImage (tangentCoordinates u) (C j)) := by
  intro I
  rcases I.eq_empty_or_nonempty with rfl | ne
  · simp [collectionRank_empty]
  have b := hc I ne
  rw [collectionRank,← collectionSpan_linearImage]
  change I.card+1 ≤ Module.finrank ℝ (collectionSpan C I) at b
  have loss := projected_rank_loss u (collectionSpan C I)
  split_ifs at loss <;> omega

/-- Ordinary criticality gives proportional free-slot mixed measures in
every slice of the distinguished slot. The proportionality scalar may
depend on the slicing line. -/
theorem critical_projected_proportional (H X Y : Body (m+3)) (D : Fin m → Body (m+3))
    (hc : CriticalCollection (Fin.cons H D))
    (null : ∀ T, afVolume T X (Fin.cons H D) = afVolume T Y (Fin.cons H D))
    (dom : quadraticArea D X X + quadraticArea D Y Y ≤ quadraticArea D X Y + quadraticArea D X Y)
    (u : Sphere (m+3)) (hu : u.val ∈ (affineSpan ℝ (H : Set (Space (m+3)))).direction) :
    let π := linearImage (tangentCoordinates u)
    let E := fun j => π (D j)
    ∃ a : ℝ, ∀ T, afVolume T (π X) E-afVolume T (π Y) E = a*afVolume T (π H) E := by
  let π := linearImage (tangentCoordinates u)
  let E := fun j => π (D j)
  let B := ballBody (m+2)
  have full : (interior (B : Set (Space (m+2)))).Nonempty := ⟨0,
    (Metric.isOpen_ball.subset_interior_iff.mpr Metric.ball_subset_closedBall) (Metric.mem_ball_self zero_lt_one)⟩
  have ess := hc.essential_project (Fin.cons H D) u
  have fam : (fun j => π ((Fin.cons H D : Fin (m+1) → Body (m+3)) j)) = Fin.cons (π H) E :=
    funext fun j => Fin.cases rfl (fun _ => rfl) j
  change EssentialCollection (fun j => π ((Fin.cons H D : Fin (m+1) → Body (m+3)) j)) at ess
  rw [fam] at ess
  have hr : 0 < afVolume (π H) B E := by
    rw [afVolume_comm]
    exact (mixedVolume_pos_iff_essentialCollection _).mpr ((essentialCollection_cons_full_iff (le_refl _) B full _).mpr ess)
  have rr : 0 < afVolume B B E :=
    (mixedVolume_pos_iff_essentialCollection _).mpr ((essentialCollection_cons_full_iff (le_refl _) B full _).mpr
      ((essentialCollection_cons_full_iff (show m+1 ≤ m+2 by omega) B full _).mpr (essentialCollection_tail _ _ ess)))
  exact signed_null_proportional E (π X) (π Y) (π H) B rr hr (primitive_on_every_projection H X Y D null u)
    (projected_signed_square_zero H X Y D null dom u hu)

end AFEquality
