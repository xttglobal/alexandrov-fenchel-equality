/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ConjugateHessianDisintegrationPlanar
import AFEquality.WallLeafPlanar
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! The affine pencil of dual Hessian measures on a straight-chord chart. -/

noncomputable section
namespace AFEquality.ConjugateHessianDisintegration
open Set Filter MeasureTheory Extrusion Extrusion.WallLeaf WallEdge
open scoped ContDiff Topology RealInnerProductSpace

variable {K : Set (Space 2)}

def dualEntry (W : MixedChartWindow 2) (S : Slice K) : W.Entry :=
  ⟨S.conjugate,S.convex_conjugate.subset (subset_univ _) W.convex⟩

def dualHessian (W : MixedChartWindow 2) (j : Fin 3) (S : Slice K) : Tensor 2 :=
  planarHessian W j (dualEntry W S)

private theorem conjugate_action (W : MixedChartWindow 2) (j : Fin 3) (S : Slice K)
    (a b : Fin 2) {G : Set (Space 2)} (sub : G ⊆ interior W.region)
    {ζ : Space 2 → ℝ} (test : TestOn G ζ) :
    (∫ᵛ p, ζ p ∂•(dualHessian W j S a b)) = -∫ p, ⟪S.point p,axis a⟫*partialD b ζ p := by
  have c : Continuous S.conjugate := continuous_iff_continuousAt.mpr fun p =>
    (S.hasFDerivAt_conjugate p).continuousAt
  have cd : Continuous fun p => ⟪S.point p,axis a⟫ := S.continuous_point.inner continuous_const
  have der (p) : fderiv ℝ S.conjugate p (axis a) = ⟪S.point p,axis a⟫ := by
    rw [(S.hasFDerivAt_conjugate p).fderiv]; rfl
  have first := test.partialD b
  have second := first.partialD a
  change (∫ᵛ p, ζ p ∂•(planarHessian W j (dualEntry W S) a b)) = _
  rw [planarHessian_distribution W j _ a b ζ ⟨test.1,test.2.1,test.2.2.trans sub⟩]
  have ibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := S.conjugate) (g := partialD b ζ) (v := axis a)
    (by simp only [der]; exact (cd.mul first.1.continuous).integrable_of_hasCompactSupport first.2.1.mul_left)
    ((c.mul second.1.continuous).integrable_of_hasCompactSupport second.2.1.mul_left)
    ((c.mul first.1.continuous).integrable_of_hasCompactSupport first.2.1.mul_left)
    (fun p _ => (S.hasFDerivAt_conjugate p).differentiableAt)
    (fun p _ => first.1.differentiable (by simp) p)
  change (∫ x, S.conjugate x * fderiv ℝ (partialD b ζ) x (axis a)) = _
  simpa only [der] using ibp

/-- Differences of the conjugate gradients on the open slope chart determine
the affine combination of Hessian measures, including singular components. -/
theorem dualHessian_affine (W : MixedChartWindow 2) (j : Fin 3) (L R S : Slice K)
    {G : Set (Space 2)} (op : IsOpen G) (sub : G ⊆ interior W.region) (l r : ℝ)
    (point : ∀ p ∈ G, S.point p=l • L.point p+r • R.point p)
    (a b : Fin 2) {D : Set (Space 2)} (ms : MeasurableSet D) (inside : D ⊆ G) :
    dualHessian W j S a b D = l*dualHessian W j L a b D+r*dualHessian W j R a b D := by
  let H := fun (T : Slice K) => dualHessian W j T a b
  have zero := restrict_zero_of_tests (H S-(l • H L+r • H R)) op (by
    intro ζ cf cs supp
    have test : TestOn G ζ := ⟨cf,cs,supp⟩
    have integ (m : SignedMeasure (Space 2)) : m.Integrable ζ := by
      letI := variation_finite m
      exact cf.continuous.integrable_of_hasCompactSupport cs
    rw [VectorMeasure.integral_sub_vectorMeasure (integ _) (integ _),
      VectorMeasure.integral_add_vectorMeasure (integ _) (integ _),
      VectorMeasure.integral_smul_vectorMeasure,VectorMeasure.integral_smul_vectorMeasure]
    change (∫ᵛ x, ζ x ∂•(dualHessian W j S a b))-
      (l*(∫ᵛ x, ζ x ∂•(dualHessian W j L a b))+r*(∫ᵛ x, ζ x ∂•(dualHessian W j R a b)))=0
    rw [conjugate_action W j S a b sub test,conjugate_action W j L a b sub test,conjugate_action W j R a b sub test]
    let g (T : Slice K) (p : Space 2) := ⟪T.point p,axis a⟫*partialD b ζ p
    have ig (T : Slice K) : Integrable (g T) := ((T.continuous_point.inner continuous_const).mul
      (test.partialD b).1.continuous).integrable_of_hasCompactSupport (test.partialD b).2.1.mul_left
    have e : g S = fun p => l*g L p+r*g R p := by
      funext p
      by_cases hp : p ∈ G
      · simp only [g,point p hp,inner_add_left,real_inner_smul_left]; ring
      · have hzero := image_eq_zero_of_notMem_tsupport (f := partialD b ζ)
          (fun h => hp ((test.partialD b).2.2 h))
        simp [g,hzero]
    change -(∫ p, g S p)-(l*(-∫ p, g L p)+r*(-∫ p, g R p))=0
    rw [e,integral_add ((ig L).const_mul l) ((ig R).const_mul r),integral_const_mul,integral_const_mul]
    ring)
  have val := congrArg (fun m : SignedMeasure (Space 2) => m D) zero
  simpa only [VectorMeasure.restrict_apply _ op.measurableSet ms,inter_eq_left.mpr inside,
    _root_.sub_apply,_root_.add_apply,_root_.smul_apply,smul_eq_mul,_root_.zero_apply,sub_eq_zero,H] using val

/-- The dual Hessian interpolates between any two heights when the slice
subgradients are transported along the primal chords. -/
theorem chord_pencil (W : MixedChartWindow 2) (j : Fin 3) (F : ℝ → Slice K)
    {Y : Set (Space 2)} (openY : IsOpen Y) (inK : Y ⊆ K) (w : Space 2 → Space 2)
    {s t u : ℝ} (ht : t < u)
    (chart : ∀ h ∈ ({s,t,u} : Set ℝ), ∀ y ∈ Y, y+h • w y ∈ K ∧
      subgradOn K (F 0).f y = subgradOn K (F h).f (y+h • w y))
    (sub : (F 0).point ⁻¹' Y ⊆ interior W.region) (a b : Fin 2)
    {D : Set (Space 2)} (ms : MeasurableSet D) (inc : D ⊆ (F 0).point ⁻¹' Y) :
    dualHessian W j (F s) a b D = ((u-s)/(u-t))*dualHessian W j (F t) a b D+
      ((s-t)/(u-t))*dualHessian W j (F u) a b D := by
  apply dualHessian_affine W j (F t) (F u) (F s) (openY.preimage (F 0).continuous_point) sub _ _ _ a b ms inc
  intro p hp
  let y := (F 0).point p
  have hy : y ∈ Y := hp
  have pt (h) (hh : h ∈ ({s,t,u} : Set ℝ)) : (F h).point p=y+h • w y :=
    (F 0).point_transport (F h) (inK hy) _ _ (chart h hh _ hy).1 (chart h hh _ hy).2 rfl
  rw [pt s (by simp),pt t (by simp),pt u (by simp),smul_add,smul_add,smul_smul,smul_smul]
  have e₀ : (u-s)/(u-t)+(s-t)/(u-t)=1 := by field_simp [sub_ne_zero.mpr ht.ne']; ring
  have e₁ : (u-s)/(u-t)*t+(s-t)/(u-t)*u=s := by field_simp [sub_ne_zero.mpr ht.ne']; ring
  rw [show ((u-s)/(u-t)) • y + ((u-s)/(u-t)*t) • w y + (((s-t)/(u-t)) • y + ((s-t)/(u-t)*u) • w y) =
      (((u-s)/(u-t)) • y+((s-t)/(u-t)) • y)+(((u-s)/(u-t)*t) • w y+((s-t)/(u-t)*u) • w y) by abel,
    ← add_smul,← add_smul,e₀,e₁,one_smul]

end AFEquality.ConjugateHessianDisintegration
