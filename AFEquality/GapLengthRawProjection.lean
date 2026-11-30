/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawWindowStrip
import AFEquality.GapLengthSource

/-! Projecting the strip onto the two coordinates used in a
page. Interior in the projected plane lifts to intrinsic interior of
the original hull, so the strip incidence applies even outside the ball of
anchors. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module

def gapPageProjection : Space 3 →ₗ[ℝ] ℝ × ℝ where
  toFun x := (x 0,x 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem gap_projected_interior {H : Set (Space 3)} {θ s x : ℝ}
    (plane : ∀ w, w ∈ affineSpan ℝ H ↔ w 2=θ*w 1)
    (inside : (s,x) ∈ interior (gapPageProjection '' H)) :
    xyz s x (θ*x) ∈ intrinsicInterior ℝ H := by
  let A := affineSpan ℝ H
  let w := xyz s x (θ*x)
  have wa : w ∈ A := (plane w).mpr (by simp [w])
  let π (p : A) := gapPageProjection p.val
  have continuousπ : Continuous π := gapPageProjection.continuous_of_finiteDimensional.comp continuous_subtype_val
  apply mem_intrinsicInterior.mpr
  refine ⟨⟨w,wa⟩,mem_interior_iff_mem_nhds.mpr ?_,rfl⟩
  have atw : π ⟨w,wa⟩ ∈ interior (gapPageProjection '' H) := by
    simpa only [π,w,gapPageProjection,LinearMap.coe_mk,AddHom.coe_mk,xyz_first,xyz_second] using inside
  filter_upwards [continuousπ.continuousAt.tendsto (isOpen_interior.mem_nhds atw)] with p hp
  obtain ⟨y,hy,eq⟩ := interior_subset hp
  have same : y=p.val := by
    have one := congrArg Prod.fst eq
    have two := congrArg Prod.snd eq
    change y 0=p.val 0 at one
    change y 1=p.val 1 at two
    have h₁ := (plane y).mp (subset_affineSpan ℝ H hy)
    have h₂ := (plane p.val).mp p.property
    ext n
    fin_cases n <;> first | exact one | exact two | exact h₁.trans ((congrArg (θ*·) two).trans h₂.symm)
  change p.val ∈ H
  exact same ▸ hy

theorem gap_axis_distance (s z : ℝ) : dist (xyz s 0 0) (xyz z 0 0)=|s-z| := by
  rw [dist_eq_norm]
  simp [xyz,← sub_smul,norm_smul]

theorem gap_project_edgeHull {Ω : Set (Space 3)} {f : Space 3 → ℝ} {z r : ℝ} (q : Space 3)
    (horizontal : (gapRuling Ω f (xyz z 0 0) : Set (Space 3)) = range (fun s : ℝ => xyz s 0 0)) :
    gapPageProjection '' gapEdgeHull Ω f (xyz z 0 0) q r =
      gapStripHull (fun w => (gapRuling Ω f w : Set (Space 3))) z r q := by
  have near : gapPageProjection '' gapEdge Ω f (xyz z 0 0) r =
      Icc (z-r) (z+r) ×ˢ ({0} : Set ℝ) := by
    ext y
    constructor
    · rintro ⟨w,⟨hw,hb⟩,rfl⟩
      obtain ⟨s,rfl⟩ := horizontal ▸ hw
      have dist := mem_closedBall.mp hb
      rw [gap_axis_distance] at dist
      have inI : s ∈ Icc (z-r) (z+r) := ⟨by linarith [(abs_le.mp dist).1],by linarith [(abs_le.mp dist).2]⟩
      simpa [gapPageProjection] using inI
    · rintro ⟨⟨lo,hi⟩,hy⟩
      change y.2=0 at hy
      refine ⟨xyz y.1 0 0,⟨horizontal.symm ▸ mem_range_self _,mem_closedBall.mpr ?_⟩,?_⟩
      · rw [gap_axis_distance]; exact abs_le.mpr ⟨by linarith,by linarith⟩
      · exact Prod.ext (by simp [gapPageProjection]) (by simpa [gapPageProjection] using hy.symm)
  dsimp only [gapEdgeHull,gapStripHull]
  rw [gapPageProjection.image_convexHull,image_union,near]
  rfl

theorem gapPartnerLine_eq_of_range {L M : GapPartnerLine}
    (same : range L.point=range M.point) : L=M := by
  have atx (x : ℝ) : L.point x=M.point x := by
    obtain ⟨y,eq⟩ := same ▸ mem_range_self (f := L.point) x
    have e : y=x := by simpa [GapPartnerLine.point] using congrArg (fun z : Space 3 => z 1) eq
    exact e ▸ eq.symm
  have A (s : ℝ) := congrArg (fun z : Space 3 => z 0) (atx s)
  have B (s : ℝ) := congrArg (fun z : Space 3 => z 2) (atx s)
  obtain ⟨a,b,c,d⟩ := L
  obtain ⟨e,f,g,h⟩ := M
  have a0 := A 0; have a1 := A 1; have b0 := B 0; have b1 := B 1
  simp [GapPartnerLine.point,GapPartnerLine.axis,GapPartnerLine.heightAt] at a0 a1 b0 b1
  congr 1 <;> linarith

end AFEquality.Parabolic
