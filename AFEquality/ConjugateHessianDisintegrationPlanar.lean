/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ConjugateHessianDisintegrationMass

/-! From polarized Alexandrov masses to the entire planar Hessian measure. -/

noncomputable section
namespace AFEquality.ConjugateHessianDisintegration
open Set Filter MeasureTheory Extrusion Extrusion.WallLeaf WallEdge
open scoped RealInnerProductSpace NNReal ENNReal Topology

private def turn (v : Space 2) : Space 2 := WithLp.toLp 2 ![-v 1,v 0]

private def probe (v : Space 2) : Space 2 →ₗ[ℝ] Space 2 :=
  LinearMap.id + (innerSL ℝ v).toLinearMap.smulRight v

private def factor (v : Space 2) : ℝ := 1+(v 0)^2+(v 1)^2

private theorem factor_pos (v : Space 2) : 0 < factor v := by unfold factor; positivity

private theorem coord_inner (p x : Space 2) : ⟪p,x⟫ = x 0*p 0+x 1*p 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two]

private theorem probe_at (v x : Space 2) (j : Fin 2) :
    probe v x j = x j+(x 0*v 0+x 1*v 1)*v j := by
  simp [probe,innerSL_apply_apply,coord_inner]

private theorem probe_equiv_aux (v x : Space 2) :
    probe (turn v) (probe v x) = factor v • x ∧ probe v (probe (turn v) x) = factor v • x := by
  constructor <;> ext j <;> fin_cases j <;> simp [probe_at,factor,turn] <;> ring

private def probeEquiv (v : Space 2) : Space 2 ≃ₗ[ℝ] Space 2 :=
  LinearEquiv.ofLinear (probe v) ((factor v)⁻¹ • probe (turn v))
    (by
      ext1 x
      change probe v ((factor v)⁻¹ • probe (turn v) x) = x
      rw [map_smul,(probe_equiv_aux v x).2,smul_smul,inv_mul_cancel₀ (factor_pos v).ne',one_smul])
    (by
      ext1 x
      change (factor v)⁻¹ • probe (turn v) (probe v x) = x
      rw [(probe_equiv_aux v x).1,smul_smul,inv_mul_cancel₀ (factor_pos v).ne',one_smul])

private theorem probe_det (v : Space 2) : |LinearMap.det (probeEquiv v).toLinearMap| = factor v := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have det : LinearMap.det (probe v) = factor v := by
    rw [← LinearMap.det_toMatrix b,Matrix.det_fin_two]
    simp [b,LinearMap.toMatrix_apply,probe_at,EuclideanSpace.basisFun_apply,factor]
    <;> ring
  change |LinearMap.det (probe v)| = _
  rw [det,abs_of_pos (factor_pos v)]

private def isotropic (V : MixedChartWindow 2) : V.Entry :=
  V.addEntry (V.rankOneQuadratic (axis 0)) (V.rankOneQuadratic (axis 1))

private def testEntry (V : MixedChartWindow 2) (v : Space 2) : V.Entry :=
  V.addEntry (isotropic V) (V.rankOneQuadratic v)

private theorem test_quad (V : MixedChartWindow 2) (v : Space 2) :
    (testEntry V v).val = quad (probe v) := by
  funext x
  change ⟪x,axis 0⟫^2/2+⟪x,axis 1⟫^2/2+⟪x,v⟫^2/2=⟪probe v x,x⟫/2
  simp [coord_inner,probe_at,axis]
  <;> ring

private def inverseTest (W : MixedChartWindow 2) (v : Space 2) : W.Entry :=
  W.scaleEntry ⟨(factor v)⁻¹,(inv_pos.mpr (factor_pos v)).le⟩ (testEntry W (turn v))

private theorem inverse_quad (W : MixedChartWindow 2) (v : Space 2) :
    (inverseTest W v).val = quad (probeEquiv v).symm.toLinearMap := by
  ext x
  change (factor v)⁻¹*(testEntry W (turn v)).val x=⟪(factor v)⁻¹ • probe (turn v) x,x⟫/2
  rw [test_quad,real_inner_smul_left]; unfold quad; ring

private theorem mass_probe (V : MixedChartWindow 2) (i : Fin 3) (f : V.Entry) (v : Space 2)
    {D : Set (Space 2)} (ms : MeasurableSet D) :
    (pairMass V i f (testEntry V v)).real D =
      (pairMass V i f (isotropic V)).real D+(V.mixedHessianTensor i (fun _ => f) v v) D := by
  rw [pairMass_comm V i f (testEntry _ _)]
  have add : pairMass V i (testEntry V v) f = pairMass V i (isotropic V) f+
        pairMass V i (V.rankOneQuadratic v) f :=
      V.mass_add i _ _ _ _ (fun _ _ => rfl)
  rw [add,measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),pairMass_comm V i (isotropic V) f,
      V.mixedHessianTensor_diagonal,Measure.toSignedMeasure_apply_measurable ms]

private theorem inverse_mass (W : MixedChartWindow 2) (j : Fin 3) (c : W.Entry) (v : Space 2)
    {D : Set (Space 2)} (ms : MeasurableSet D) :
    (pairMass W j c (inverseTest W v)).real D =
      (factor v)⁻¹*(pairMass W j c (testEntry W (turn v))).real D := by
  let B : Fin 1 → W.Entry := fun _ => c
  have e : W.ofEntry (inverseTest W v) = (factor v)⁻¹ • W.ofEntry (testEntry W (turn v)) :=
    Subtype.ext rfl
  have eq := congrArg (fun g => W.mixedOperator j B g D) e
  simp only [map_smul,W.mixedOperator_convex,_root_.smul_apply,smul_eq_mul,
    Measure.toSignedMeasure_apply_measurable ms] at eq
  rw [pairMass_comm W j c (inverseTest W v),pairMass_comm W j c (testEntry W (turn v))]
  exact eq

/-- The complete planar distributional Hessian is the pushforward of the dual
cofactor, evaluated on any Borel set in the two localization windows. -/
theorem planar_duality {K : Set (Space 2)} (S : Slice K)
    (V W : MixedChartWindow 2) (i j : Fin 3)
    (f : V.Entry) (c : W.Entry) {D : Set (Space 2)} (ms : MeasurableSet D)
    (pr : D ⊆ interior V.region) (ins : D ⊆ interior K) (du : S.point ⁻¹' D ⊆ interior W.region)
    (hf : ∀ x ∈ D, f.val =ᶠ[𝓝 x] S.f)
    (hc : ∀ p ∈ S.point ⁻¹' D, c.val =ᶠ[𝓝 p] S.conjugate) (a b : Fin 2) :
    planarHessian V i f a b D = cofactor (planarHessian W j c) a b (S.point ⁻¹' D) := by
  let D' := S.point ⁻¹' D
  have ms' : MeasurableSet D' := ms.preimage S.continuous_point.measurable
  let F := V.mixedHessianTensor i (fun _ => f)
  let C := W.mixedHessianTensor j (fun _ => c)
  have probe_eq (v : Space 2) :
      (pairMass V i f (isotropic V)).real D+F v v D =
      (pairMass W j c (isotropic W)).real D'+C (turn v) (turn v) D' := by
    have sym (x y : Space 2) : ⟪probeEquiv v x,y⟫ = ⟪probeEquiv v y,x⟫ := by
      change ⟪probe v x,y⟫=⟪probe v y,x⟫
      simp only [coord_inner,probe_at]; ring
    have pos (x : Space 2) : 0 ≤ ⟪probeEquiv v x,x⟫ := by
      change 0 ≤ ⟪probe v x,x⟫
      simp only [coord_inner,probe_at]
      nlinarith only [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 0*v 0+x 1*v 1)]
    have eq := mixed_duality S V W i j f c (probeEquiv v) sym pos _ _
      (test_quad V v) (inverse_quad W v) ms pr ins du hf hc
    rw [probe_det,inverse_mass W j c v ms',← mul_assoc,mul_inv_cancel₀ (factor_pos v).ne',one_mul,
      mass_probe V i f v ms,mass_probe W j c (turn v) ms'] at eq
    exact eq
  have turn0 : turn 0 = 0 := by ext k; fin_cases k <;> simp [turn]
  have iso := probe_eq 0
  simp only [turn0,map_zero,LinearMap.zero_apply,_root_.zero_apply,add_zero] at iso
  have diag (v : Space 2) : F v v D = C (turn v) (turn v) D' := by
    linarith only [probe_eq v,iso]
  have rot₀ : turn (axis 0) = axis 1 := by ext k; fin_cases k <;> simp [turn,axis]
  have rot₁ : turn (axis 1) = -axis 0 := by ext k; fin_cases k <;> simp [turn,axis]
  have rot₂ : turn (axis 0+axis 1) = axis 1-axis 0 := by ext k; fin_cases k <;> simp [turn,axis]
  have h₀ := diag (axis 0)
  have h₁ := diag (axis 1)
  have h₂ := diag (axis 0+axis 1)
  have fs : F (axis 1) (axis 0) = F (axis 0) (axis 1) := V.mixedHessianTensor_symm i _ _ _
  have cs : C (axis 1) (axis 0) = C (axis 0) (axis 1) := W.mixedHessianTensor_symm j _ _ _
  rw [rot₀] at h₀
  rw [rot₁] at h₁
  rw [rot₂] at h₂
  simp only [map_neg,LinearMap.neg_apply,neg_neg] at h₁
  simp only [map_add,LinearMap.add_apply,map_sub,LinearMap.sub_apply,_root_.add_apply,
    _root_.sub_apply,fs,cs] at h₂
  rw [cofactor_planarHessian]
  fin_cases a <;> fin_cases b
  · change 2*F (axis 1) (axis 1) D=2*C (axis 0) (axis 0) D'
    rw [h₁]
  · change -(2*F (axis 1) (axis 0) D)=2*C (axis 0) (axis 1) D'
    rw [fs]
    linarith only [h₀,h₁,h₂]
  · change -(2*F (axis 0) (axis 1) D)=2*C (axis 1) (axis 0) D'
    rw [cs]
    linarith only [h₀,h₁,h₂]
  · change 2*F (axis 0) (axis 0) D=2*C (axis 1) (axis 1) D'
    rw [h₀]

end AFEquality.ConjugateHessianDisintegration
