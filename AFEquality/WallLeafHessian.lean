/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallLeafCalibration
import AFEquality.WallLeafIsometry
import AFEquality.LocalMongeAmpereIBP

/-! Identification of the singular one-leaf tensor with the planar cofactor. -/

noncomputable section
namespace AFEquality.Extrusion.WallLeaf
open Set MeasureTheory MixedChartWindow WallEdge
open scoped ContDiff NNReal

variable (V : MixedChartWindow 2) (i : Fin 3) (U : V.Entry)

/-- The coefficient matrix represents the distributional Hessian on the window. -/
theorem planarHessian_distribution : IsHessianOn (planarHessian V i U) U.val (interior V.region) :=
  planarHessian_of_quadratic_tests V i U fun a f hf =>
    V.mixed_monge_ampere_integration_by_parts i (fun _ => V.rankOneQuadratic a) U f
      (hf.1.of_le (by decide)) hf.2.1 hf.2.2

/-- The two background entries can be interchanged in the canonical
three-dimensional mixed Hessian. -/
theorem tensor_swap_entries (W : MixedChartWindow 3) (j : Fin 4) (u g : W.Entry) (v w : Space 3) :
    W.mixedHessianTensor j (Fin.cons u (fun _ => g)) v w =
      W.mixedHessianTensor j (Fin.cons g (fun _ => u)) v w := by
  let B : Fin 2 → W.Entry := Fin.cons u (fun _ => g)
  let C : Fin 2 → W.Entry := Fin.cons g (fun _ => u)
  have mass (f : W.Entry) : W.mass j (Fin.cons f B) = W.mass j (Fin.cons f C) := by
    let F := W.representative j ∘ Fin.cons f B
    have re : W.representative j ∘ Fin.cons f C = F ∘ Equiv.swap 1 2 := by
      funext a
      fin_cases a <;> simp [F,B,C,Equiv.swap_apply_def] <;> rfl
    unfold MixedChartWindow.mass
    rw [re,bodyChartMeasure_perm]
  have same {μ ν : Measure (Space 3)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (eq : μ = ν) : μ.toSignedMeasure = ν.toSignedMeasure := by subst ν; rfl
  let h := W.quadraticPairMap v w
  obtain ⟨f,p,eq⟩ := h.property
  change W.mixedOperator j B h = W.mixedOperator j C h
  rw [W.mixedOperator_rep j B _ f p eq,W.mixedOperator_rep j C _ f p eq,same (mass f),same (mass p)]

/-- The one-leaf formula for the tangent entries, expressed using the
distributional Hessian of the planar restriction. The normal components
follow directly from `one_leaf_tensor` by projecting the normal to
zero. -/
theorem one_leaf_cofactor (W : MixedChartWindow 3) (g u : W.Entry) (q : Space 3) (k : ℝ≥0)
    (window : plane '' V.region ⊆ W.region) (slice : EqOn (u.val ∘ plane) U.val V.region)
    {E : Set (Space 2)} (me : MeasurableSet E) (inc : E ⊆ interior V.region)
    (inside : plane '' E ⊆ interior W.region)
    (kink : ∀ x ∈ E, {p | innerSL ℝ p ∈ subgradOn W.domain g.val (plane x)} =
      (fun t : ℝ => q + t • normal) '' Icc 0 (k:ℝ)) (a b : Fin 2) :
    W.mixedHessianTensor 0 (Fin.cons u (fun _ => g)) (plane (axis a)) (plane (axis b)) (plane '' E) =
      ((k:ℝ)/6) * cofactor (planarHessian V 0 U) a b E := by
  rw [tensor_swap_entries W 0 u g,one_leaf_tensor W V g u U q k window slice me inc inside kink,cofactor_planarHessian]
  simp only [projection,plane,drop_insertZero,planarCofactor,_root_.smul_apply,smul_eq_mul]
  ring

/-- In the original chart, an arbitrary translated orthonormal frame gives
the same cofactor normalization. -/
theorem one_leaf_affine_cofactor (W : MixedChartWindow 3) (e : Space 3 ≃ᵃⁱ[ℝ] Space 3)
    (j : Fin 4) (g u : W.Entry) (q : Space 3) (k : ℝ≥0)
    (window : plane '' V.region ⊆ e ⁻¹' W.region)
    (slice : EqOn ((u.val ∘ e) ∘ plane) U.val V.region) {D : Set (Space 2)}
    (ms : MeasurableSet D) (inc : D ⊆ interior V.region)
    (inside : e '' (plane '' D) ⊆ interior W.region)
    (kink : ∀ x ∈ D, {p | innerSL ℝ p ∈ subgradOn W.domain g.val (e (plane x))} =
      (fun t : ℝ => q + t • e.linearIsometryEquiv normal) '' Icc 0 (k:ℝ)) (a b : Fin 2) :
    W.mixedHessianTensor j (Fin.cons u (fun _ => g)) (e.linearIsometryEquiv (plane (axis a)))
      (e.linearIsometryEquiv (plane (axis b))) (e '' (plane '' D)) =
      ((k:ℝ)/6) * cofactor (planarHessian V 0 U) a b D := by
  rw [tensor_swap_entries W j u g,one_leaf_affine_frame W e j g u q k V U window slice ms inc inside kink,cofactor_planarHessian]
  simp only [LinearIsometryEquiv.symm_apply_apply,projection,plane,drop_insertZero,
    planarCofactor,_root_.smul_apply,smul_eq_mul]
  ring

end AFEquality.Extrusion.WallLeaf
