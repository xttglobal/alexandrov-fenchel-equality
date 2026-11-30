/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SmoothFluxChain

/-! Energy of a smooth convex difference on a compact chart patch where its gap is at least −δ. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set MeasureTheory
variable {m : ℕ} (W : MixedChartWindow (m+1)) (i : Fin (m+2)) (B : Fin m → W.Entry)

theorem compact_mul_integrable {K : Set (Space (m+1))} (compact : IsCompact K)
    {f g : Space (m+1) → ℝ} (cf : Continuous f) (bg : BoundedBorel g) :
    IntegrableOn (fun x => f x*g x) K (W.traceMass i B) := by
  have b := ((BoundedBorel.compact_indicator compact cf).mul bg).integrable (W.traceMass i B)
  refine b.integrableOn.congr ?_
  filter_upwards [ae_restrict_mem compact.measurableSet] with x hx
  rw [indicator_of_mem hx]

theorem compact_flux_integrable {K : Set (Space (m+1))} (compact : IsCompact K)
    (θ u v : Space (m+1) → ℝ) (cθ : Continuous θ) (cu : ContDiff ℝ 1 u) (cv : ContDiff ℝ 1 v) :
    IntegrableOn (fun x => θ x*W.fluxForm i B u v x) K (W.traceMass i B) := by
  have cp (h : Space (m+1) → ℝ) (ch : ContDiff ℝ 1 h) (a : Fin (m+1)) : Continuous (axisDerivative h a) :=
    (ch.continuous_fderiv (by decide)).clm_apply continuous_const
  have bi (a b : Fin (m+1)) := W.compact_mul_integrable i B compact
    ((cθ.mul (cp u cu a)).mul (cp v cv b)) (W.clippedDensity_bounded i B a b)
  change IntegrableOn (fun x => θ x * ∑ a, ∑ b, axisDerivative u a x * axisDerivative v b x * W.clippedDensity i B a b x) K _
  simp only [Finset.mul_sum]
  apply integrable_finsetSum; intro a _
  apply integrable_finsetSum; intro b _
  simpa only [IntegrableOn,Pi.mul_apply,mul_assoc] using bi a b

theorem fluxWeight_layer_bound {δ : ℝ} (pos : 0<δ) (g h : W.Entry)
    (cg : ContDiff ℝ 2 g.val) (ch : ContDiff ℝ 2 h.val) (θ : Space (m+1) → ℝ)
    (cθ : ContDiff ℝ 2 θ) (loc : W.Localized θ) (nonneg : ∀ x, 0≤θ x)
    (lower : ∀ x, θ x≠0 → -δ ≤ g.val x-h.val x) :
    let τ := W.traceMass i B
    let w := fun x => g.val x-h.val x
    let L := fun f => W.traceOperator i B (actualHessian f)
    let K := tsupport θ
    Real.exp (-1)*(∫ x in {x | w x ≤ δ}, θ x*W.fluxForm i B w w x ∂τ.restrict K) ≤
      δ^2*(∫ x, fluxWeight δ (w x)*L θ x ∂τ) + δ*Real.exp 1*(∫ x, θ x*L g.val x ∂τ) := by
  let τ := W.traceMass i B
  let w := fun x => g.val x-h.val x
  let L := fun f => W.traceOperator i B (actualHessian f)
  let K := tsupport θ
  let P := fun x => fluxWeight δ (w x)
  let q := W.fluxForm i B w w
  have cw : ContDiff ℝ 2 w := cg.sub ch
  have cP : ContDiff ℝ 2 P := ((fluxWeight_smooth δ).of_le (by decide)).comp cw
  have θP := cθ.continuous.mul cP.continuous
  have lb (f : Space (m+1) → ℝ) (sf : ContDiff ℝ 2 f) := W.traceOperator_bounded i B (actualHessian_continuous sf)
  have ih := W.compact_mul_integrable i B loc.1 cθ.continuous (lb g.val cg)
  have iq := W.compact_flux_integrable i B loc.1 θ w w cθ.continuous (cw.of_le (by decide)) (cw.of_le (by decide))
  have iwq : Integrable (fun x => θ x*P x*q x) (τ.restrict K) := W.compact_flux_integrable i B loc.1 (fun x => θ x*P x) w w θP (cw.of_le (by decide)) (cw.of_le (by decide))
  have iwh : Integrable (fun x => θ x*P x*L g.val x) (τ.restrict K) := W.compact_mul_integrable i B loc.1 θP (lb g.val cg)
  have iwk : Integrable (fun x => θ x*P x*L h.val x) (τ.restrict K) := W.compact_mul_integrable i B loc.1 θP (lb h.val ch)
  have trim (F : Space (m+1) → ℝ) : (∫ x in K, θ x*F x ∂τ) = ∫ x, θ x*F x ∂τ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x out => by rw [image_eq_zero_of_notMem_tsupport out,zero_mul]
  have green : (∫ x in K, θ x*L P x ∂τ) = ∫ x, P x*L θ x ∂τ :=
    (trim _).trans (W.smooth_trace_reciprocity i B θ P cθ cP (.inl loc))
  have ident : δ^2*(∫ x, P x*L θ x ∂τ) = (∫ x in K, θ x*P x*q x ∂τ) -
      δ*(∫ x in K, θ x*P x*L g.val x ∂τ)+δ*(∫ x in K, θ x*P x*L h.val x ∂τ) := by
    rw [← green,←integral_const_mul,←integral_const_mul,←integral_const_mul]
    have frac := integral_sub iwq (iwh.const_mul δ)
    have whole := integral_add (iwq.sub (iwh.const_mul δ)) (iwk.const_mul δ)
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at frac whole
    rw [← frac,← whole]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem loc.1.measurableSet] with x hx
    have hi := W.fluxWeight_trace_identity i B pos g.val h.val cg ch (interior_subset (loc.2 hx))
    change δ^2*L P x=P x*q x-δ*P x*L g.val x+δ*P x*L h.val x at hi
    linear_combination θ x*hi
  have est := exponential_layer_energy (τ.restrict K) pos w θ q (L g.val) (L h.val)
    (∫ x, P x*L θ x ∂τ) cw.continuous.measurable nonneg (ae_restrict_of_ae (W.fluxForm_nonnegative i B w))
    (W.smooth_trace_nonnegative i B g cg loc.1 loc.2) (W.smooth_trace_nonnegative i B h ch loc.1 loc.2)
    lower iq ih iwq iwh ident
  simpa only [trim] using est

end AFEquality.Extrusion.MixedChartWindow
