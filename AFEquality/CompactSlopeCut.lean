/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CompactSlopeCutGeometry
import AFEquality.CutColumnTrace
import AFEquality.GapTransitionLimit
import AFEquality.LocalizedFluxCauchy
import AFEquality.PlateauFluxEnergy

/-! On an open region of zero canonical mixed mass, cutting the mixed Hessian by
any compact set of subgradients preserves column divergence. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set Filter MeasureTheory
open scoped Topology
variable {m : ℕ} (W : MixedChartWindow (m+1)) (i : Fin (m+2)) (B : Fin m → W.Entry)

private theorem contact_column_integral (φ : W.Entry) {D : Set (Space (m+1))} (op : IsOpen D)
    (inside : D ⊆ interior W.region) (zero : W.mass i (Fin.cons φ B) D=0)
    (P : Set (Space (m+1) →L[ℝ] ℝ)) (cp : IsCompact P)
    (f : Space (m+1) → ℝ) (cf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (supp : tsupport f ⊆ D) (b : Fin (m+1)) :
    (∫ x in slopeHit W.domain φ.val P, W.rowFlux i B f b x ∂W.traceMass i B)=0 := by
  let K := tsupport f
  let V := slopeHit W.domain φ.val P
  let τ := W.traceMass i B
  let F := W.rowFlux i B f b
  have ms : MeasurableSet V := measurable_slopeHit W.isOpen φ.property cp
  have zoff (x) (out : x∉K) : F x=0 := W.rowFlux_zero_off i B out b
  have trim : (∫ x in V, F x ∂τ) = ∫ x in K ∩ V, F x ∂τ := by
    rw [←Measure.restrict_restrict hc.measurableSet]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero zoff).symm
  rw [show (∫ x in slopeHit W.domain φ.val P, W.rowFlux i B f b x ∂W.traceMass i B) = _ from trim]
  obtain ⟨θ,cθ,kθ,sθ,nn,one⟩ := smooth_compact_plateau hc op supp
  let T := tsupport θ
  have sub : K ⊆ T := fun x hx => subset_tsupport _ (by change θ x≠0; rw [one x hx]; norm_num)
  by_cases hit : (T ∩ V).Nonempty
  · let δ := fun n : ℕ => 1/((n:ℝ)+1)
    have pos (n : ℕ) : 0<δ n := by dsimp [δ]; positivity
    have t : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have loc : W.Localized θ := ⟨kθ,sθ.trans inside⟩
    obtain ⟨w,g,h,cw,wp,eq,sg,sh,approx,small⟩ := W.localized_gap_regularization i B φ θ cθ.continuous kθ loc.2
      (measure_mono_null sθ zero) P cp hit δ pos
    let v := fun j (x : Space (m+1)) => (g j).val x - (h j).val x
    let u := fun j (x : Space (m+1)) => fluxPlateau (v j x/δ j)
    let L := fun j => {x | 0<w x ∧ w x≤2*δ j}
    have cv (j) : ContDiff ℝ 2 (v j) := (sg j).sub (sh j)
    have cu (j) : ContDiff ℝ 1 (u j) := (fluxPlateau_smooth.of_le (by decide)).comp (((cv j).of_le (by decide)).div_const _)
    have lm (j) : MeasurableSet (L j) := (measurableSet_lt measurable_const cw.measurable).inter (measurableSet_le cw.measurable measurable_const)
    obtain ⟨A,ap,energy⟩ := W.uniform_plateau_energy i B θ cθ loc nn
    obtain ⟨R,rB⟩ := hc.exists_bound_of_continuousOn cf.continuous.continuousOn
    let R' := max (0:ℝ) R
    have rp : 0≤R' := le_max_left _ _
    have z (j x) (kx : x∈K) (outside : x∉L j) : W.rowFlux i B (u j) b x=0 := by
      have error := abs_le.mp (approx j x (sub kx))
      have off : v j x/δ j ∉ Icc (1/2) 1 := by
        intro hI
        have h1 := (le_div_iff₀ (pos j)).mp hI.1
        have h2 := (div_le_one (pos j)).mp hI.2
        apply outside; change 0<w x ∧ w x≤2*δ j
        change -(δ j/4) ≤ v j x-w x ∧ v j x-w x≤δ j/4 at error
        constructor <;> linarith [error.1,error.2,pos j]
      simp only [rowFlux,u,partial_plateau _ ((cv j).of_le (by decide)),deriv_fluxPlateau_zero off,zero_div,zero_mul,Finset.sum_const_zero]
    have ij (j) : (∫ x in K, u j x*F x ∂τ)^2 ≤ (A*R'^2)*τ.real (L j) := by
      let S := K ∩ L j
      have ident : (∫ x in K, f x*W.rowFlux i B (u j) b x ∂τ) = ∫ x in S, f x*W.rowFlux i B (u j) b x ∂τ := by
        rw [show S=L j ∩ K from inter_comm ..,←Measure.restrict_restrict (lm j)]
        apply Eq.symm
        rw [←integral_indicator (lm j)]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
        by_cases mem : x ∈ L j
        · exact indicator_of_mem mem _
        · rw [indicator_of_notMem mem,z j x hx mem,mul_zero]
      have test := W.test_times_rowFlux i B (u j) f (cu j) cf ⟨hc,supp.trans inside⟩ b
      rw [show (∫ x in K, u j x*F x ∂τ) = _ from test,ident,neg_sq]
      have cs := W.column_transition_bound i B (u j) f θ (cu j) cf.continuous cθ.continuous nn T kθ b S (hc.measurableSet.inter (lm j))
        (inter_subset_left.trans sub) (fun x hx => one x hx.1) R' (fun x hx => (rB x hx.1).trans (le_max_right _ _)) rp
      have e := energy (δ j) (pos j) (g j) (h j) (sg j) (sh j) (fun x hx => by linarith [(abs_le.mp (approx j x hx)).1,wp x hx,pos j]) (small j)
      calc
        _ ≤ _ := cs
        _ ≤ A*(R'^2*τ.real S) := mul_le_mul_of_nonneg_right e (mul_nonneg (sq_nonneg _) measureReal_nonneg)
        _ ≤ A*(R'^2*τ.real (L j)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right) (sq_nonneg _)) ap
        _ = _ := by ring
    have lim := gap_plateau_limit τ hc.measurableSet w cw.measurable v (fun j => (cv j).continuous.measurable) F
      ((W.rowFlux_bounded i B cf hc b).integrable τ).integrableOn δ pos t (fun x hx => wp x (sub hx)) (fun j x hx => approx j x (sub hx))
    have e : K ∩ {x | w x=0}=K ∩ V := by ext x; exact and_congr_right fun hx => eq x (sub hx)
    rw [e] at lim
    have mass := (positive_layer_vanishes τ w cw.measurable δ t).const_mul (A*R'^2)
    have done := le_of_tendsto_of_tendsto' (lim.pow 2) mass ij
    rw [mul_zero] at done
    exact sq_eq_zero_iff.mp (le_antisymm done (sq_nonneg _))
  · have e : K ∩ V=∅ := not_nonempty_iff_eq_empty.mp (fun ⟨x,hx⟩ => hit ⟨x,sub hx.1,hx.2⟩)
    rw [e,setIntegral_empty]

/-- Compact-slope forward implication of the vessel theorem. -/
theorem compact_slope_cut_divergence (φ : W.Entry) {D : Set (Space (m+1))} (op : IsOpen D)
    (inside : D ⊆ interior W.region) (zero : W.mass i (Fin.cons φ B) D=0)
    (P : Set (Space (m+1) →L[ℝ] ℝ)) (cp : IsCompact P) :
    ColumnDivergenceFree D (cutTensor (fun u v => W.mixedHessianTensor i B u v) (slopeHit W.domain φ.val P)) := by
  intro f cf hc supp b
  exact (W.cut_column_trace i B (measurable_slopeHit W.isOpen φ.property cp) f cf hc b).trans
    (W.contact_column_integral i B φ op inside zero P cp f cf hc supp b)

end AFEquality.Extrusion.MixedChartWindow
