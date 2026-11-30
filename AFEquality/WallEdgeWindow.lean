/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallEdgeProduct
import AFEquality.WallLeafQuadratic

/-! Transfer of a planar Hessian test to a smaller chart window. -/

noncomputable section
namespace AFEquality.WallEdge
open Set Filter MeasureTheory Metric
open Extrusion Extrusion.WallLeaf Extrusion.MixedChartWindow
open scoped Topology RealInnerProductSpace

/-- On a smaller compact window the same chart bodies represent the
quadratic test and the convex entry. Their full bilinear tensor therefore
agrees on all Borel subsets of the common window interior. -/
theorem tensor_subwindow (V W : MixedChartWindow 2) (i : Fin 3) (u : V.Entry) (g : W.Entry)
    (win : W.region ⊆ V.region) (same : EqOn u.val g.val W.region)
    {D : Set (Space 2)} (md : MeasurableSet D) (inc : D ⊆ interior W.region)
    (a b : Space 2) :
    V.mixedHessianTensor i (fun _ => u) a b D = W.mixedHessianTensor i (fun _ => g) a b D := by
  have old := inc.trans (interior_mono win)
  let T := V.mixedHessianTensor i (fun _ => u)
  let S := W.mixedHessianTensor i (fun _ => g)
  have diag (w : Space 2) : T w w D = S w w D := by
    let A : Fin 2 → V.Entry := Fin.cons (V.rankOneQuadratic w) (fun _ : Fin 1 => u)
    let B : Fin 2 → W.Entry := Fin.cons (W.rankOneQuadratic w) (fun _ : Fin 1 => g)
    let C := V.representative i ∘ A
    have rep (j) : EqOn (chartFunction i (C j)) (B j).val W.region := by
      refine Fin.cases ?_ (fun _ => ?_) j
      · exact (V.representative_eq i (V.rankOneQuadratic w)).mono win
      · exact ((V.representative_eq i u).mono win).trans same
    rw [show T w w = (V.mass i A).toSignedMeasure from V.mixedHessianTensor_diagonal ..,
      show S w w = (W.mass i B).toSignedMeasure from W.mixedHessianTensor_diagonal ..,
      Measure.toSignedMeasure_apply_measurable md,Measure.toSignedMeasure_apply_measurable md]
    rw [W.mass_eq_restrict_of_representation i B C rep]
    change ((bodyChartMeasure i C).restrict (interior V.region)).real D = _
    rw [measureReal_restrict_apply md,measureReal_restrict_apply md,inter_eq_left.mpr inc,inter_eq_left.mpr old]
  have sum := diag (a+b)
  have t : T b a=T a b := V.mixedHessianTensor_symm ..
  have s : S b a=S a b := W.mixedHessianTensor_symm ..
  simp only [map_add,LinearMap.add_apply,_root_.add_apply,t,s] at sum
  change T a b D=S a b D
  linarith only [sum,diag a,diag b]

/-- A single affine function interpolates the whole open diameter of a
ball when all its compact subintervals satisfy the secant identity. -/
theorem affine_on_ball_seam {R : ℝ} (pos : 0<R) (u : Space 2 → ℝ)
    (sec : ∀ a b z : ℝ, (∀ s ∈ Icc a b, point s 0 ∈ ball 0 R) → z ∈ Icc a b →
      (b-a)*(u (point z 0)-u (point a 0))=(z-a)*(u (point b 0)-u (point a 0))) :
    ∃ A : Space 2 →L[ℝ] ℝ, ∃ B : ℝ, ∀ x ∈ ball 0 R, x 1=0 → u x=A x+B := by
  let k := R/2
  let f (s : ℝ) := u (point s 0)
  have hp : 0<k := by dsimp [k]; linarith
  have hk : k<R := by dsimp [k]; linarith
  have singleZero : (EuclideanSpace.single (1 : Fin 2) (0:ℝ)) = 0 := by ext j; simp [EuclideanSpace.single_apply]
  have radius (s : ℝ) : point s 0 ∈ ball 0 R ↔ |s|<R := by
    simp [point,singleZero,mem_ball_zero_iff,EuclideanSpace.norm_single]
  have inside {a b : ℝ} (ha : -R<a) (hb : b<R) : ∀ s ∈ Icc a b, point s 0 ∈ ball 0 R :=
    fun _ hs => (radius _).mpr (abs_lt.mpr ⟨ha.trans_le hs.1,hs.2.trans_lt hb⟩)
  have eq (s : ℝ) (hs : |s|<R) : k*(f s-f 0)=s*(f k-f 0) := by
    rcases le_total s 0 with h|h
    · have e := sec s k 0 (inside (abs_lt.mp hs).1 hk) ⟨h,hp.le⟩
      change (k-s)*(f 0-f s)=(0-s)*(f k-f s) at e
      linarith only [e]
    · rcases le_total s k with low|high
      · simpa only [sub_zero] using sec 0 k s (inside (by linarith) hk) ⟨h,low⟩
      · have e := sec 0 s k (inside (by linarith) (abs_lt.mp hs).2) ⟨hp.le,high⟩
        simpa only [sub_zero] using e.symm
  refine ⟨((f k-f 0)/k) • EuclideanSpace.proj 0,f 0,?_⟩
  intro x hx zero
  have xeq : point (x 0) 0 = x := by simpa [zero] using point_coords x
  have e := eq (x 0) ((radius _).mp (xeq.symm ▸ hx))
  change u x=(f k-f 0)/k*x 0+f 0
  rw [← show f (x 0)=u x from congrArg u xeq]
  field_simp
  linarith only [e]

end AFEquality.WallEdge
