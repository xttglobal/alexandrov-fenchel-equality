/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BlockProjectionSpace
import AFEquality.CriticalBlockTests

/-! The homogeneous pullback of support differences by orthogonal projection. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set
variable {n d : ℕ}

private def rayEval (x : Space d) : C(Sphere d,ℝ) →ₗ[ℝ] ℝ :=
  if hx : x = 0 then 0 else ‖x‖ • (ContinuousMap.evalCLM ℝ (unitDirection x hx)).toLinearMap

private theorem rayEval_support (U : Body d) (x : Space d) : rayEval x (sphereSupport U) = h U x := by
  by_cases hx : x = 0
  · subst x
    have e := atomTest_normalAtom U 0
    simpa [rayEval] using e
  · rw [rayEval,dif_neg hx]
    change ‖x‖*h U (NormedSpace.normalize x) = h U x
    rw [← h_smul_normal U _ (norm_nonneg x),NormedSpace.norm_smul_normalize x]

private theorem lift_eval (S : Submodule ℝ (Space n)) (s : Module.finrank ℝ S = d)
    (p : differenceSpace d) (P Q : Body d) (e : p.val = sphereSupport P-sphereSupport Q)
    (u : Sphere n) : rayEval (orthogonalCoordinates S s u.val) p.val =
      (asDifference (includeBody S s P) (includeBody S s Q)).val u := by
  rw [e,map_sub,rayEval_support,rayEval_support]
  change h P _ - h Q _ = h (includeBody S s P) u.val - h (includeBody S s Q) u.val
  rw [h_includeBody,h_includeBody]

/-- The lift denoted by J in the paper, a linear map on support differences. -/
def intrinsicLift (S : Submodule ℝ (Space n)) (s : Module.finrank ℝ S = d) :
    differenceSpace d →ₗ[ℝ] differenceSpace n where
  toFun p := by
    let f := fun u : Sphere n => rayEval (orthogonalCoordinates S s u.val) p.val
    have cv : Continuous f := by
      obtain ⟨P,Q,e⟩ := p.property
      exact (asDifference (includeBody S s P) (includeBody S s Q)).val.continuous.congr
        (fun u => (lift_eval S s p P Q e u).symm)
    refine ⟨⟨f,cv⟩,?_⟩
    obtain ⟨P,Q,e⟩ := p.property
    exact ⟨includeBody S s P,includeBody S s Q,ContinuousMap.ext (lift_eval S s p P Q e)⟩
  map_add' p q := Subtype.ext (ContinuousMap.ext fun u => (rayEval (orthogonalCoordinates S s u.val)).map_add p.val q.val)
  map_smul' r p := Subtype.ext (ContinuousMap.ext fun u => (rayEval (orthogonalCoordinates S s u.val)).map_smul r p.val)

theorem intrinsicLift_difference (S : Submodule ℝ (Space n)) (s : Module.finrank ℝ S = d) (P Q : Body d) :
    intrinsicLift S s (asDifference P Q) = asDifference (includeBody S s P) (includeBody S s Q) :=
  Subtype.ext (ContinuousMap.ext (lift_eval S s (asDifference P Q) P Q rfl))

/-- The pointwise absolute value is again a difference of support functions. -/
def absoluteDifference (f : differenceSpace n) : differenceSpace n := by
  refine ⟨⟨fun u => |f.val u|,f.val.continuous.abs⟩,?_⟩
  obtain ⟨P,Q,rep⟩ := f.property
  let H := hullPair P Q
  refine ⟨H+H,P+Q,ContinuousMap.ext fun u => ?_⟩
  have eval := congrArg (fun g : C(Sphere n,ℝ) => g u) rep
  change f.val u = h P u.val-h Q u.val at eval
  change |f.val u| = h (H+H) u.val - h (P+Q) u.val
  rw [eval,h_add,h_add,show h H u.val = max (h P u.val) (h Q u.val) from h_hullPair ..]
  rcases le_total (h P u.val) (h Q u.val) with h|h
  · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]; ring

theorem intrinsicLift_abs (S : Submodule ℝ (Space n)) (s : Module.finrank ℝ S = d)
    (f : differenceSpace d) (u : Sphere n) :
    (intrinsicLift S s (absoluteDifference f)).val u = |(intrinsicLift S s f).val u| := by
  let x := orthogonalCoordinates S s u.val
  change rayEval x (absoluteDifference f).val = |rayEval x f.val|
  by_cases hx : x = 0
  · simp [rayEval,hx]
  · rw [rayEval,dif_neg hx]
    change ‖x‖ * |f.val (unitDirection x hx)| = |‖x‖ * f.val (unitDirection x hx)|
    rw [abs_mul,abs_of_nonneg (norm_nonneg _)]

end AFEquality.SubspaceProduct
