/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawFrame
import AFEquality.GapLengthRawAngles
import AFEquality.GapLengthRawAxis

/-! The same labels, directions and nonzero slope denominators after
adapting the axes at a particular gap. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module RuledQuadric
open scoped RealInnerProductSpace

def gapPageFrame (p : Space 3) (A : Space 3 ≃ₗᵢ[ℝ] Space 3) : Space 3 ≃ᵃⁱ[ℝ] Space 3 :=
  A.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ p)

@[simp] theorem gapPageFrame_apply (p : Space 3) (A : Space 3 ≃ₗᵢ[ℝ] Space 3) (z : Space 3) :
    gapPageFrame p A z=p+A z := by change A z+p=p+A z; abel

theorem gapFlatSpace_frame {Ω : Set (Space 3)} {f : Space 3 → ℝ} (p : Space 3)
    (A : Space 3 ≃ₗᵢ[ℝ] Space 3) (z : Space 3) :
    (gapFlatSpace ((gapPageFrame p A) ⁻¹' Ω) (f ∘ gapPageFrame p A) z).map A.toLinearEquiv.toLinearMap =
      gapFlatSpace Ω f (p+A z) := by
  rw [gapFlatSpace,gapFlatSpace,Submodule.map_span]
  congr 1
  ext w
  obtain ⟨v,rfl⟩ := A.surjective w
  change A v ∈ A '' _ ↔ _
  rw [A.injective.mem_set_image]
  simp only [flatDirectionsOn,mem_setOf_eq,mem_preimage,Function.comp_apply,gapPageFrame_apply,
    map_add,map_sub,map_smul,add_assoc,add_sub_assoc]

theorem gapFlatSpace_frame_iff {Ω : Set (Space 3)} {f : Space 3 → ℝ} (p : Space 3)
    (A : Space 3 ≃ₗᵢ[ℝ] Space 3) (z v : Space 3) :
    v ∈ gapFlatSpace ((gapPageFrame p A) ⁻¹' Ω) (f ∘ gapPageFrame p A) z ↔
      A v ∈ gapFlatSpace Ω f (p+A z) := by
  rw [← gapFlatSpace_frame p A z]
  exact ⟨fun h => ⟨v,h,rfl⟩,fun ⟨w,hw,e⟩ => A.injective e ▸ hw⟩

def GapRulingWindow.in_frame {Ω F a R} {S : GapNullBall Ω F a R} (W : GapRulingWindow S)
    (p : Space 3) (A : Space 3 ≃ₗᵢ[ℝ] Space 3) : GapRulingWindow (S.in_frame (gapPageFrame p A)).1 := by
  let e := gapPageFrame p A
  refine ⟨W.permutation,W.radius,W.positive,W.small,?_⟩
  intro z hz ext
  have dist : dist (e z) a=dist z (e.symm a) := by simpa using e.dist_map z (e.symm a)
  have zin : e z ∈ ball a W.radius := mem_ball.mpr (dist.symm ▸ mem_ball.mp hz)
  have dom : z ∈ e ⁻¹' Ω := S.contains (ball_subset_closedBall (W.inside zin))
  obtain ⟨pair,diff⟩ := W.labels _ zin (((S.in_frame e).2 z dom).mp ext)
  have maps (j : Fin 3) := gapFlatSpace_frame (Ω := Ω) (f := F (W.permutation j)) p A z
  constructor
  · ext v
    rw [gapFlatSpace_frame_iff,gapFlatSpace_frame_iff]
    simpa [gapPageFrame_apply,e] using SetLike.ext_iff.mp pair (A v)
  · intro eq
    apply diff
    simpa only [e,gapPageFrame_apply] using
      (maps 0).symm.trans ((congrArg (Submodule.map A.toLinearEquiv.toLinearMap) eq).trans (maps 1))

theorem gap_axis_inner (A : Space 3 ≃ₗᵢ[ℝ] Space 3) (u : Space 3) :
    ⟪A u,A (gapAxis 1)⟫ = u 0 := by
  rw [A.inner_map_map]
  simp [gapAxis,xyz,EuclideanSpace.inner_single_right]

theorem gap_transverse_coordinate (A : Space 3 ≃ₗᵢ[ℝ] Space 3) (d v : Space 3) {a b : ℝ}
    (ax : A (gapAxis 1)=d) (other : A (xyz a b 0)=v) (u : Space 3) :
    gapTransversePairing d v (A u) = b*u 1 := by
  rw [← ax,← other,gapTransversePairing,A.inner_map_map,gap_axis_inner,gap_axis_inner]
  simp [xyz,inner_add_right,real_inner_smul_right,EuclideanSpace.inner_single_right]

end AFEquality.Parabolic
