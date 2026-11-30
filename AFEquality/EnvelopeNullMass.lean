/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BoundaryEnvelope
import AFEquality.LocalMongeAmpere
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Vanishing Monge–Ampère mass of the boundary envelope away from its generating
set. The dual maximum over the boundary has a unique maximizer almost everywhere. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory Filter
open scoped RealInnerProductSpace NNReal

/-- At a differentiability point of a dual maximum, every touching affine minorant
gives the derivative. The additive constant cancels in the minimum test. -/
private theorem derivative_at_dual_contact {n : ℕ} {f : Space n → ℝ} {p x : Space n} {r : ℝ}
    (hf : DifferentiableAt ℝ f p) (minor : ∀ q, ⟪x,q⟫-r ≤ f q)
    (eq : ⟪x,p⟫-r = f p) : fderiv ℝ f p = innerSL ℝ x := by
  have hm : IsLocalMin (fun q => f q - innerSL ℝ x q) p := by
    apply Eventually.of_forall
    intro q
    change f p - ⟪x,p⟫ ≤ f q - ⟪x,q⟫
    linarith [minor q]
  exact sub_eq_zero.mp (hm.hasFDerivAt_eq_zero (hf.hasFDerivAt.sub
    (innerSL ℝ x).hasFDerivAt))

private theorem compact_dual_maximum {n : ℕ} {S : Set (Space n)} (hc : IsCompact S)
    (hne : S.Nonempty) {φ : Space n → ℝ} (hφ : ContinuousOn φ S) :
    ∃ (f : Space n → ℝ) (y : Space n → Space n) (R : ℝ≥0), LipschitzWith R f ∧
      (∀ p, y p ∈ S ∧ ⟪p,y p⟫-φ (y p) = f p) ∧
      ∀ p (z : Space n × ℝ), z ∈ boundaryGraphHull S φ → ⟪p,z.1⟫-z.2 ≤ f p := by
  classical
  have ex (p : Space n) := hc.exists_isMaxOn hne ((innerSL ℝ p).continuous.continuousOn.sub hφ)
  choose y hy hmax using ex
  let f (p : Space n) := ⟪p,y p⟫ - φ (y p)
  have bound (p : Space n) {z : Space n} (hz : z ∈ S) : ⟪p,z⟫ - φ z ≤ f p := hmax p hz
  obtain ⟨R,hR⟩ := hc.isBounded.exists_norm_le
  have diff (p q : Space n) : f p - f q ≤ R.toNNReal * dist p q := by
    have h := bound q (hy p)
    have e := real_inner_le_norm (p-q) (y p)
    rw [inner_sub_left] at e
    have hb := mul_le_mul_of_nonneg_left ((hR _ (hy p)).trans (Real.le_coe_toNNReal R))
      (norm_nonneg (p-q))
    rw [dist_eq_norm,mul_comm (R.toNNReal : ℝ)]
    change ⟪p,y p⟫-φ (y p)-f q ≤ _
    linarith
  have lip : LipschitzWith R.toNNReal f := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [Real.dist_eq,abs_le]
    have rev := diff q p
    rw [dist_comm q p] at rev
    exact ⟨by linarith,diff p q⟩
  refine ⟨f,y,R.toNNReal,lip,fun p => ⟨hy p,rfl⟩,?_⟩
  intro p z hz
  let A := (innerSL ℝ p).comp (ContinuousLinearMap.fst ℝ (Space n) ℝ) -
    ContinuousLinearMap.snd ℝ (Space n) ℝ
  apply (convexHull_min (t := {z | A z ≤ f p}) _ (convex_halfSpace_le A.toLinearMap.isLinear _)) hz
  rintro _ ⟨z,hz,rfl⟩
  exact bound p hz

/-- Almost every tilt of a continuous function on a nonempty compact subset
has a unique minimizing point. This applies even if the compact set is nonconvex. -/
theorem ae_unique_tilted_minimizer {n : ℕ} {S : Set (Space n)} (hc : IsCompact S)
    (hne : S.Nonempty) {φ : Space n → ℝ} (hφ : ContinuousOn φ S) :
    ∀ᵐ p : Space n ∂volume, ∃! z, z ∈ S ∧ IsMinOn (fun x => φ x-⟪p,x⟫) S z := by
  obtain ⟨f,y,R,lip,hy,bound⟩ := compact_dual_maximum hc hne hφ
  have minor (q : Space n) {x : Space n} (hx : x ∈ S) : ⟪q,x⟫-φ x ≤ f q :=
    bound q (x,φ x) (subset_convexHull ℝ _ ⟨x,hx,rfl⟩)
  filter_upwards [lip.ae_differentiableAt (μ := volume)] with p hp
  obtain ⟨hyp,ey⟩ := hy p
  refine ⟨y p,⟨hyp,isMinOn_iff.mpr (fun x hx => ?_)⟩,?_⟩
  · linarith [minor p hx]
  · rintro x ⟨hx,hm⟩
    have hm' := isMinOn_iff.mp hm _ hyp
    have e : ⟪p,x⟫-φ x = f p := (minor p hx).antisymm (by linarith)
    have dx := derivative_at_dual_contact (x := x) (r := φ x) hp
      (fun q => by rw [real_inner_comm q x]; exact minor q hx) (by rwa [real_inner_comm p x])
    have dy := derivative_at_dual_contact (x := y p) (r := φ (y p)) hp
      (fun q => by rw [real_inner_comm q (y p)]; exact minor q hyp) (by rwa [real_inner_comm p (y p)])
    exact ext_inner_right ℝ fun v => DFunLike.congr_fun (dx.symm.trans dy) v

/-- Wherever a function agrees on the entire convex hull with
the envelope, slopes based off the generating set form a Lebesgue null set.
The domain for the subgradients may be larger than the convex hull. -/
theorem boundaryEnvelope_slopes_null {n : ℕ} {S Ω : Set (Space n)} (hc : IsCompact S)
    (hne : S.Nonempty) (hin : convexHull ℝ S ⊆ Ω) {φ ψ : Space n → ℝ}
    (hφ : ContinuousOn φ S) (agree : EqOn ψ (boundaryEnvelope S φ) (convexHull ℝ S)) :
    volume {p : Space n | innerSL ℝ p ∈ subgradientImage Ω (convexHull ℝ S \ S) ψ} = 0 := by
  obtain ⟨f,y,R,lip,hy,onHull⟩ := compact_dual_maximum hc hne hφ
  have null : ∀ᵐ p : Space n ∂volume,
      innerSL ℝ p ∉ subgradientImage Ω (convexHull ℝ S \ S) ψ := by
    filter_upwards [lip.ae_differentiableAt (μ := volume)] with p hp
    rintro ⟨x,⟨hx,hxout⟩,hs⟩
    have hg := (envelope_le_iff hc hφ hx).1
    have minor (q : Space n) : ⟪x,q⟫ - ψ x ≤ f q := by
      rw [real_inner_comm q x,agree hx]
      exact onHull q _ hg
    obtain ⟨hyp,ey⟩ := hy p
    have ys := subset_convexHull ℝ S hyp
    have sup := hs (y p) (hin ys)
    rw [map_sub,innerSL_apply_apply,innerSL_apply_apply,agree ys] at sup
    have ys' := (envelope_le_iff hc hφ ys).2 (subset_convexHull ℝ _ ⟨y p,hyp,rfl⟩)
    have eq : ⟪x,p⟫ - ψ x = f p := by
      apply (minor p).antisymm
      rw [← ey,real_inner_comm p x]
      linarith
    have dx := derivative_at_dual_contact hp minor eq
    have dy := derivative_at_dual_contact (x := y p) (r := φ (y p)) hp
      (fun q => by rw [real_inner_comm]; exact onHull q _ (subset_convexHull ℝ _ ⟨y p,hyp,rfl⟩))
      (by rwa [real_inner_comm])
    have xy : x = y p := ext_inner_right ℝ fun v => DFunLike.congr_fun (dx.symm.trans dy) v
    exact hxout (xy.symm ▸ hyp)
  simpa only [not_not] using ae_iff.mp null

end AFEquality
