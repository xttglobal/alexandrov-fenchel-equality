/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MinkowskiMaximizer
import AFEquality.WulffVariation
import AFEquality.DiagonalAreaScaling
import AFEquality.WeakContinuity

/-! Minkowski existence for every centered finite spherical measure with spanning support. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology NNReal Pointwise
variable {m : ℕ}

private theorem cons_self_eq {Q : Body (m+2)} :
    Fin.cons Q (fun _ : Fin (m+1) => Q) = fun _ => Q := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem variational_bound (μ : Measure (Sphere (m+2))) [IsFiniteMeasure μ]
    (center : centeredSpherical μ) (span : spanningSpherical μ)
    (K : Body (m+2)) (h0 : (0 : Space (m+2)) ∈ interior (K : Set _))
    (opt : ∀ L : Body (m+2), 0 < supportMean μ L →
      supportMean μ K * bodyVolume L ≤ supportMean μ L * mixedVolume (Fin.cons K (fun _ : Fin (m+1) => L)))
    (f : C(Sphere (m+2),ℝ)) :
    supportMean μ K * (∫ u, f u ∂(mixedAreaMeasure (fun _ : Fin (m+1) => K))) ≤
      ((m+2:ℕ):ℝ) * (∫ u, f u ∂μ) * bodyVolume K := by
  let S := fun Q : Body (m+2) => mixedAreaMeasure (fun _ : Fin (m+1) => Q)
  let v := fun Q : Body (m+2) => mixedVolume (Fin.cons K (fun _ : Fin (m+1) => Q))
  let d := ((m+2:ℕ):ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have integr (g : C(Sphere (m+2),ℝ)) (ν : Measure _) [IsFiniteMeasure ν] : Integrable g ν :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨t,W,cv,hw⟩ := exists_wulff_variations K h0 f
  have ct : Tendsto (fun j => fun _ : Fin (m+1) => W j) atTop (𝓝 (fun _ => K)) :=
    tendsto_pi_nhds.mpr (fun _ => cv)
  have cm : Tendsto (fun j => S (W j)) atTop (𝓝 (S K)) :=
    ((continuous_mixedArea_family mixedAreaMeasure mixedAreaMeasure_represents).tendsto _).comp ct
  have integ : Tendsto (fun j => ∫ u, f u ∂(S (W j))) atTop (𝓝 (∫ u, f u ∂(S K))) :=
    ((FiniteMeasure.continuous_integral_continuousMap f).tendsto _).comp cm
  have vt : Tendsto (fun j => (Fin.cons K (fun _ : Fin (m+1) => W j) : Fin (m+2) → Body (m+2))) atTop
      (𝓝 (Fin.cons K (fun _ : Fin (m+1) => K) : Fin (m+2) → Body (m+2))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact Fin.cases tendsto_const_nhds (fun _ => cv) i
  have vl : Tendsto (fun j => v (W j)) atTop (𝓝 (bodyVolume K)) := by
    have h := ((continuous_mixedVolume _).tendsto _).comp vt
    simpa only [Function.comp_def,cons_self_eq,mixedVolume_self,v] using h
  apply le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul integ) (tendsto_const_nhds.mul vl)
  intro j
  obtain ⟨tj,inside,ub,contact⟩ := hw j
  let Q := W j
  have hi : supportMean μ Q ≤ supportMean μ K + t j * (∫ u, f u ∂μ) := by
    have b := integral_mono (integr (sphereSupport Q) μ)
      ((integr (sphereSupport K) μ).add ((integr f μ).const_mul (t j))) ub
    simp only [Pi.add_apply] at b
    rw [integral_add (integr (sphereSupport K) μ) ((integr f μ).const_mul _),integral_const_mul] at b
    exact b
  have identity : d * bodyVolume Q = d * v Q + t j * (∫ u, f u ∂(S Q)) := by
    have equation := integral_congr_ae contact
    rw [integral_add (integr (sphereSupport K) (S Q)) ((integr f (S Q)).const_mul _),integral_const_mul] at equation
    have self := (mixedAreaMeasure_represents (fun _ : Fin (m+1) => Q)).2 Q
    rw [cons_self_eq,mixedVolume_self] at self
    exact self.symm.trans (equation.trans (by rw [(mixedAreaMeasure_represents (fun _ : Fin (m+1) => Q)).2 K]))
  have non : 0 ≤ v Q := mixedVolume_nonneg_of_area (mixedAreaMeasure_represents _) K
  have optimal := (opt Q (supportMean_pos_of_centered_interior μ center span Q inside)).trans
    (mul_le_mul_of_nonneg_right hi non)
  have scaled := mul_le_mul_of_nonneg_left optimal hd.le
  have eq := congrArg (fun x : ℝ => supportMean μ K * x) identity
  apply (mul_le_mul_iff_left₀ tj).mp
  change _ ≤ (d * _ * v Q) * t j
  linarith only [scaled,eq]

/-- A finite positive measure on the sphere in dimension at least two is the canonical
area measure of a full-dimensional body when it is centered and its support spans. -/
theorem minkowski_existence (μ : Measure (Sphere (m+2))) [IsFiniteMeasure μ]
    (center : centeredSpherical μ) (span : spanningSpherical μ) :
    ∃ Q : Body (m+2), (0 : Space (m+2)) ∈ interior (Q : Set _) ∧
      (mixedAreaMeasure (fun _ : Fin (m+1) => Q) : Measure _) = μ := by
  obtain ⟨K,h0,hv,hm,opt⟩ := minkowski_maximizer μ center span
  let d := ((m+2:ℕ):ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  let a := supportMean μ K / (d * bodyVolume K)
  have ap : 0 < a := div_pos hm (mul_pos hd hv)
  let t : ℝ≥0 := ⟨a ^ (((m+1:ℕ):ℝ)⁻¹), (Real.rpow_pos_of_pos ap _).le⟩
  have tp : 0 < t := Real.rpow_pos_of_pos ap _
  have eqt : (t:ℝ)^(m+1) = a := Real.rpow_inv_natCast_pow ap.le (by omega)
  refine ⟨t • K,smul_body_centered K h0 tp,?_⟩
  rw [diagonal_area_scale K t tp]
  apply measure_ext_support
  intro P
  rw [integral_smul_nnreal_measure]
  change (t:ℝ)^(m+1) * _ = _
  rw [eqt]
  let S := mixedAreaMeasure (fun _ : Fin (m+1) => K)
  have le := variational_bound μ center span K h0 opt (sphereSupport P)
  have ge := variational_bound μ center span K h0 opt (-(sphereSupport P))
  simp only [ContinuousMap.neg_apply,integral_neg] at ge
  change a * (∫ u, sphereSupport P u ∂S) = _
  dsimp [a]
  rw [div_mul_eq_mul_div,div_eq_iff (mul_pos hd hv).ne']
  dsimp only [d] at *
  linarith only [le,ge]

end AFEquality
