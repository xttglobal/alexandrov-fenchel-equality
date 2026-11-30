/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ConjugateHessianDisintegrationTransport
import Mathlib.MeasureTheory.Integral.Prod

/-! Horizontal distributional derivatives are ordinary planar slices integrated over height. -/

noncomputable section
namespace AFEquality.ConjugateHessianDisintegration
open Set Filter MeasureTheory WallEdge NullExtremeInterior
open scoped Topology ContDiff

private def horizontalInclusion : Space 2 →L[ℝ] Space 3 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => atHeight y 0
    map_add' := fun x y => by simpa using atHeight_add x y 0 0
    map_smul' := fun r x => by simpa using atHeight_smul r x 0 }

private theorem vertical_split (y : Space 2) (s : ℝ) :
    atHeight y s = horizontalInclusion y+atHeight 0 s := by
  change _ = atHeight y 0+atHeight 0 s
  rw [← atHeight_add,add_zero,zero_add]

private theorem incl_axis (a : Fin 2) : horizontalInclusion (axis a) = axis a.castSucc := by
  ext k
  fin_cases a <;> fin_cases k <;> simp [horizontalInclusion,atHeight,axis,EuclideanSpace.single_apply]

theorem partial_atHeight {ζ : Space 3 → ℝ} (cf : Differentiable ℝ ζ) (a : Fin 2) (s : ℝ) :
    partialD a (fun y => ζ (atHeight y s)) = fun y => partialD a.castSucc ζ (atHeight y s) := by
  have h (y : Space 2) : HasFDerivAt (fun u => atHeight u s) horizontalInclusion y := by
    rw [show (fun u => atHeight u s) = (fun u => horizontalInclusion u+atHeight 0 s) from funext (fun u => vertical_split u s)]
    exact horizontalInclusion.hasFDerivAt.add_const _
  funext y
  change fderiv ℝ (ζ ∘ fun u => atHeight u s) y (axis a)=_
  rw [((cf _).hasFDerivAt.comp y (h y)).fderiv]
  change fderiv ℝ ζ (atHeight y s) (horizontalInclusion (axis a))=_
  rw [incl_axis]; rfl

private theorem smooth_atHeight (s : ℝ) : ContDiff ℝ ∞ (fun y => atHeight y s) := by
  rw [show (fun u => atHeight u s) = (fun u => horizontalInclusion u+atHeight 0 s) from funext (fun u => vertical_split u s)]
  exact horizontalInclusion.contDiff.add contDiff_const

theorem test_atHeight {O : Set (Space 3)} {ζ : Space 3 → ℝ} (test : TestOn O ζ) (s : ℝ) :
    TestOn ((fun y => atHeight y s) ⁻¹' O) (fun y => ζ (atHeight y s)) := by
  let h := fun y => atHeight y s
  have ct : Continuous h := (smooth_atHeight s).continuous
  have sub : tsupport (fun y => ζ (atHeight y s)) ⊆ h ⁻¹' tsupport ζ :=
    closure_minimal (fun y hy => subset_tsupport ζ hy) ((isClosed_tsupport _).preimage ct)
  refine ⟨test.1.comp (smooth_atHeight s),?_,sub.trans (preimage_mono test.2.2)⟩
  apply (test.2.1.image continuous_horizontal).of_isClosed_subset (isClosed_tsupport _)
  intro y hy
  exact ⟨atHeight y s,sub hy,horizontal_atHeight ..⟩

private def coordinates : Space 3 ≃ᵐ ℝ × Space 2 :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

private theorem coordinates_preserving : MeasurePreserving coordinates volume volume := by
  exact ((MeasurePreserving.id (μ := (volume : Measure ℝ))).prod (PiLp.volume_preserving_toLp (Fin 2))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).comp (PiLp.volume_preserving_ofLp (Fin 3)))

private theorem coordinates_inv (x : Space 3) :
    atHeight (coordinates x).2 (coordinates x).1=x := by
  change atHeight (WithLp.toLp 2 (fun i : Fin 2 => x ((2 : Fin 3).succAbove i))) (x 2)=x
  ext k
  fin_cases k <;> simp [atHeight,Fin.succAbove]

theorem integral_horizontal_slices {F : Space 3 → ℝ} (ig : Integrable F) :
    (∫ x, F x) = ∫ s, ∫ y, F (atHeight y s) := by
  let G (z : ℝ × Space 2) := F (atHeight z.2 z.1)
  have eq (x : Space 3) : G (coordinates x)=F x := congrArg F (coordinates_inv x)
  have ig' : Integrable G volume := (coordinates_preserving.integrable_comp_emb coordinates.measurableEmbedding).mp
    (by simpa only [Function.comp_def,eq] using ig)
  calc
    _ = ∫ x, G (coordinates x) := integral_congr_ae (ae_of_all _ fun x => (eq x).symm)
    _ = ∫ z, G z := coordinates_preserving.integral_comp' G
    _ = _ := integral_prod G ig'

/-- Fubini on smooth tests identifies the horizontal entries of the
three-dimensional Hessian with the integrated planar distributional Hessians. -/
theorem horizontal_action {O : Set (Space 3)} (op : IsOpen O) {f : Space 3 → ℝ}
    (cf : ContinuousOn f O) {H : Tensor 3} (hh : IsHessianOn H f O)
    (A : ℝ → Tensor 2) (slices : ∀ s, IsHessianOn (A s) (fun y => f (atHeight y s))
      ((fun y => atHeight y s) ⁻¹' O)) (a b : Fin 2) {ζ : Space 3 → ℝ} (test : TestOn O ζ) :
    (∫ᵛ x, ζ x ∂•(H a.castSucc b.castSucc)) = ∫ s, ∫ᵛ y, ζ (atHeight y s) ∂•(A s a b) := by
  let Z := partialD a.castSucc (partialD b.castSucc ζ)
  have tz : TestOn O Z := (test.partialD b.castSucc).partialD a.castSucc
  have c : Continuous (fun x => f x*Z x) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ O
    · exact (cf.continuousAt (op.mem_nhds hx)).mul tz.1.continuous.continuousAt
    · have away : x ∉ tsupport Z := fun z => hx (tz.2.2 z)
      have hz := notMem_tsupport_iff_eventuallyEq.mp away
      apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [hz] with y hy
      simp [hy]
  rw [hh _ _ ζ test]
  change (∫ x, f x*Z x) = _
  rw [integral_horizontal_slices (c.integrable_of_hasCompactSupport tz.2.1.mul_left)]
  apply integral_congr_ae (ae_of_all _ ?_)
  intro s
  rw [slices s a b _ (test_atHeight test s),partial_atHeight (test.1.differentiable (by simp)) b,
    partial_atHeight ((test.partialD b.castSucc).1.differentiable (by simp)) a]

end AFEquality.ConjugateHessianDisintegration
