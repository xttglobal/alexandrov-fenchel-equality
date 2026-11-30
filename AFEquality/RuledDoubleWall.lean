/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallClosure
import AFEquality.BoxWallContacts
import AFEquality.RuledWallGeometry

/-! The compactness conclusion for the midpoint
contacts selected by a box witness in a normalized envelope. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module

theorem RuledPiece.double_contacts_close {Ω P : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ}
    (piece : RuledPiece Ω P F) (op : IsOpen Ω) (cv : ∀ j, ConvexOn ℝ Ω (F j))
    {R r : ℝ} (Rpos : 0 < R) (Rcap : R ≤ 2) (inc : closedBall (0 : Space 3) R ⊆ Ω)
    (adapt : ∀ x ∈ ball (0 : Space 3) R, height x=0 → x ∈ P)
    (env : ∀ j, EqOn (F j) (boundaryEnvelope (sphere 0 R) (F j)) (closedBall 0 R))
    (hr : 0 < r) (small : r ≤ R/1048576) {x : Space 3} (box : x ∈ parabolicBox r)
    (N : Space 3 →L[ℝ] ℝ)
    (kernel : N.toLinearMap.ker=Submodule.span ℝ (flatDirectionsOn Ω (∑ j ∈ ({0}ᶜ : Finset (Fin 3)), F j) x))
    (rank : finrank ℝ (Submodule.span ℝ (flatDirectionsOn Ω (∑ j ∈ ({0}ᶜ : Finset (Fin 3)), F j) x))=2)
    (p : Fin 2 → Space 3 →L[ℝ] ℝ) (h : Fin 2 → ℝ) (positive : ∀ j, 0 < h j)
    (fiber : ∀ j, subgradOn Ω (F ((0:Fin 3).succAbove j)) x=(fun t : ℝ => p j+t • N) '' Icc 0 (h j)) :
    let S (j : Fin 2) := clippedWallContact Ω (F ((0:Fin 3).succAbove j)) (p j) N (h j) R
    (∀ a b : Space 3, segment ℝ a b ⊆ intrinsicFrontier ℝ (S 0 ∩ S 1) ∩ ball 0 R →
      F 0 (chord (1/2) a b)=(F 0 a+F 0 b)/2) →
    S 0 ∩ S 1 ⊆ ball 0 R := by
  intro S edge
  let V := N.toLinearMap.ker
  let plane := AffineSubspace.mk' x V
  let j' (i : Fin 2) := (0 : Fin 3).succAbove i
  let T := R/256
  have pos : 0 < T := by dsimp [T]; positivity
  have cap : 64*T ≤ 1 := by dsimp [T]; linarith
  have room : 16*T ≤ R := by dsimp [T]; linarith
  have tiny : r ≤ T/4096 := by dsimp [T]; linarith
  have inside : x ∈ ball (0 : Space 3) R := mem_ball_zero_iff.mpr
    ((norm_from_box box (by linarith)).trans_lt (by linarith))
  have data := box_wall_clipped_contacts op F cv 0 N inside inc kernel p h positive fiber (fun j => env (j' j))
  have incOpen : ball (0 : Space 3) R ⊆ Ω := ball_subset_closedBall.trans inc
  have doubled (i) := piece.double_affinity op (convex_ball 0 R) incOpen adapt ((0 : Fin 3).succAbove_ne i) (cv (j' i))
  have side (i) := piece.contact_side (convex_ball 0 R) incOpen adapt (j' i) (cv (j' i)) (wallMiddleSlope (p i) N (h i))
  obtain ⟨odd,uflat⟩ := piece.odd_affinity op (convex_ball 0 R) incOpen adapt (cv 0)
  have dim : finrank ℝ plane.direction=2 := by rw [AffineSubspace.direction_mk',show V=_ from kernel,rank]
  have patch (t) (ht : t ∈ Icc (-(64*T)) (64*T)) (s) (hs : s ∈ Icc (-(64*T)) (64*T)) :
      gridPoint s t ∈ ball (0 : Space 3) R := by
    have B := norm_le_abs_coords (gridPoint s t)
    simp only [gridPoint,xyz_first,xyz_second,xyz_third] at B
    have pr := mul_le_mul (abs_le.mpr hs) (show |t| ≤ 1 from (abs_le.mpr ht).trans cap) (abs_nonneg _) (by positivity : 0 ≤ 64*T)
    rw [← abs_mul,mul_one] at pr
    apply mem_ball_zero_iff.mpr
    change ‖xyz s t (s*t)‖ < R
    dsimp only [T] at hs ht pr
    linarith only [B,abs_le.mpr hs,abs_le.mpr ht,pr,Rpos]
  have start : x ∈ S 0 ∩ S 1 := data.2.2.1
  exact double_wall_closes op pos cap room hr tiny incOpen S (fun j => F (j' j)) (F 0)
    (fun j => cv _) (cv _) (fun j => (data.1 j).1) (fun j => (data.1 j).2.1)
    dim (fun j => (data.1 j).2.2.1) (fun j => (data.1 j).2.2.2) data.2.1
    (fun j => wallMiddleSlope (p j) N (h j)) (fun _ _ hz => hz.2)
    (fun j => (side j).imp (fun h z hz => h z ⟨hz.1.2,hz.2⟩) (fun h z hz => h z ⟨hz.1.2,hz.2⟩))
    (fun j => (doubled j).1) (fun j => (doubled j).2) odd uflat patch edge start box

end AFEquality.Parabolic
