/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NullExtremeInteriorCoordinates
import AFEquality.RulingGapOrientedUnits
import AFEquality.GapLengthRawContact

/-! A continuous third-coordinate normalization of the flat line on an
open patch of original extreme points. -/

noncomputable section
namespace AFEquality.NullExtremeInterior
open Set Metric Module Filter Parabolic RuledQuadric
open scoped Topology

structure ChordPatch (Ω : Set (Space 3)) (f : Space 3 → ℝ) where
  O : Set (Space 3)
  openSet : IsOpen O
  convexSet : Convex ℝ O
  center : (0 : Space 3) ∈ O
  inside : O ⊆ Ω
  slope : Space 3 → Space 2
  continuousSlope : ContinuousOn slope O
  line : ∀ x ∈ O, gapFlatSpace Ω f x = ℝ ∙ atHeight (slope x) 1
  along : ∀ x ∈ O, ∀ z ∈ O, z ∈ gapRuling Ω f x → slope z=slope x
  subgrad : ∀ x ∈ O, ∀ z ∈ O, z ∈ gapRuling Ω f x → subgradOn Ω f z = subgradOn Ω f x

/-- Shrink an original null ball about a chosen extreme point, here expressed
in coordinates where that point is the origin and its ruling is nonhorizontal. -/
theorem exists_chordPatch {Ω F a R} (S : GapNullBall Ω F a R)
    (center : (0 : Space 3) ∈ ball a R) (neighborhood : ∀ᶠ z in 𝓝 (0 : Space 3), extremeOn Ω F z)
    (j : Fin 3) (nonhorizontal : ∀ u : Sphere 3, u.val ∈ gapFlatSpace Ω (F j) 0 → u.val 2 ≠ 0) :
    Nonempty (ChordPatch Ω (F j)) := by
  let T (x) := gapFlatSpace Ω (F j) x
  let u (x) := orientedRulingUnit (T x) 2
  let Odir : Set (Sphere 3) := {v | v.val 2 ≠ 0}
  have op : IsOpen Odir := isOpen_ne.preimage ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
  have ex0 := neighborhood.self_of_nhds
  have good := S.direction_continuity center ex0 j op nonhorizontal
  obtain ⟨r,rp,near⟩ := Metric.mem_nhds_iff.mp (neighborhood.and good)
  let d := min r ((R-dist 0 a)/4)
  have dp : 0 < d := lt_min rp (by have := mem_ball.mp center; linarith)
  have small : d ≤ (R-dist 0 a)/4 := min_le_right .. 
  let O := ball (0 : Space 3) d
  have ex {x} (hx : x ∈ O) : extremeOn Ω F x := (near (ball_subset_ball (min_le_left ..) hx)).1
  have valid {x} (hx : x ∈ O) : ∀ v : Sphere 3, v.val ∈ T x → v.val 2 ≠ 0 :=
    (near (ball_subset_ball (min_le_left ..) hx)).2 (ex hx)
  have room {x z : Space 3} (hx : x ∈ O) (hz : z ∈ O) : dist z x < R-dist x a := by
    have x0 := mem_ball.mp hx
    have z0 := mem_ball.mp hz
    have zx := dist_triangle z 0 x
    rw [dist_comm 0 x] at zx
    linarith only [x0,z0,zx,dist_triangle x 0 a,small,dp]
  have inBall {x} (hx : x ∈ O) : x ∈ ball a R := by
    simpa only [dist_self,sub_pos,mem_ball] using room hx hx
  have mem {x} (hx : x ∈ O) : (u x).val ∈ T x :=
    orientedRulingUnit_mem (S.flat_chord (inBall hx) (ex hx) j).1 2
  have nz {x} (hx : x ∈ O) : (u x).val 2 ≠ 0 := valid hx _ (mem hx)
  let w (x) := ((u x).val 2)⁻¹ • horizontal (u x).val
  have cont : ContinuousOn u O := by
    intro x hx
    exact (S.oriented_unit_continuous (inBall hx) (ex hx) j 2 (valid hx)).mono (fun _ h => ex h)
  have sl : ContinuousOn w O := by
    have cu := continuous_subtype_val.comp_continuousOn cont
    exact (((PiLp.continuous_apply 2 _ 2).comp_continuousOn cu).inv₀ (fun x hx => nz hx)).smul
      (continuous_horizontal.comp_continuousOn cu)
  refine ⟨⟨O,isOpen_ball,convex_ball ..,mem_ball_self dp,fun x hx => S.contains (ball_subset_closedBall (inBall hx)),
    w,sl,?_,?_,?_⟩⟩
  · intro x hx
    have normalized : atHeight (w x) 1 = ((u x).val 2)⁻¹ • (u x).val := by
      have h := atHeight_smul ((u x).val 2)⁻¹ (horizontal (u x).val) ((u x).val 2)
      simpa only [inv_mul_cancel₀ (nz hx),atHeight_horizontal,w] using h
    have dir : atHeight (w x) 1 ≠ 0 := by
      intro h
      have := congrArg (fun z : Space 3 => z 2) h
      simpa using this
    apply (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr ?_) ?_).symm
    · rw [normalized]; exact (T x).smul_mem _ (mem hx)
    · rw [(S.flat_chord (inBall hx) (ex hx) j).1,finrank_span_singleton dir]
  · intro x hx z hz ruling
    have eq := S.ruling_at (inBall hx) (ex hx) j ruling (room hx hz)
    have space : T z=T x := by simpa only [gapRuling,AffineSubspace.direction_mk'] using congrArg AffineSubspace.direction eq
    simp only [w,u,space]
  · intro x hx z hz ruling
    have eq := S.ruling_at (inBall hx) (ex hx) j ruling (room hx hz)
    have back : x ∈ gapRuling Ω (F j) z := eq ▸ AffineSubspace.self_mem_mk' ..
    have dom {x} (hx : x ∈ O) := S.contains (ball_subset_closedBall (inBall hx))
    ext p
    exact ⟨fun h => (S.ruling_contact (inBall hz) (ex hz) j ⟨dom hz,h⟩ back (room hz hx)).2,
      fun h => (S.ruling_contact (inBall hx) (ex hx) j ⟨dom hx,h⟩ ruling (room hx hz)).2⟩

end AFEquality.NullExtremeInterior
