/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolytopalChartMass
import AFEquality.ChartMassLimits
import AFEquality.WeakContinuity
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.UrysohnsLemma

/-! The continuous spherical weight and the polytopal measure formula of the chart. -/

noncomputable section
namespace AFEquality.Extrusion
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
variable {n : ℕ}

def chartWeight (i : Fin (n+1)) : C(Sphere (n+1),ℝ≥0) :=
  ⟨fun u => (-u.val i).toNNReal,continuous_real_toNNReal.comp
    (((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).neg)⟩

def chartWeightedMeasure (i : Fin (n+1)) (μ : FiniteMeasure (Sphere (n+1))) :
    FiniteMeasure (Sphere (n+1)) :=
  ⟨(μ : Measure _).withDensity (fun u => ((chartWeight i u : ℝ≥0) : ℝ≥0∞)),
    isFiniteMeasure_withDensity ((BoundedContinuousFunction.mkOfCompact (chartWeight i)).lintegral_lt_top_of_nnreal
      (μ : Measure _)).ne⟩

theorem continuous_chartWeightedMeasure (i : Fin (n+1)) : Continuous (chartWeightedMeasure i) := by
  apply FiniteMeasure.continuous_iff_forall_continuousMap_continuous_lintegral.mpr
  intro g
  have eq (μ : FiniteMeasure (Sphere (n+1))) :
      (∫⁻ u, (g u : ℝ≥0∞) ∂(chartWeightedMeasure i μ : Measure _)) =
      ∫⁻ u, ((chartWeight i*g) u : ℝ≥0∞) ∂(μ : Measure _) := by
    apply (lintegral_withDensity_eq_lintegral_mul (μ : Measure _)
      (chartWeight i).continuous.measurable.coe_nnreal_ennreal g.continuous.measurable.coe_nnreal_ennreal).trans
    apply lintegral_congr
    intro u
    exact (ENNReal.coe_mul ..).symm
  exact (FiniteMeasure.continuous_lintegral_continuousMap (chartWeight i*g)).congr (fun μ => (eq μ).symm)

theorem isOpenMap_gnomonic (i : Fin (n+1)) : IsOpenMap (gnomonic i) := by
  have h : IsOpen {u : Sphere (n+1) | u.val i < 0} :=
    isOpen_lt ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val) continuous_const
  exact h.isOpenMap_subtype_val.comp (gnomonicHomeomorph i).isOpenMap

/-- The compact-to-open estimate for weak convergence of finite measures.
Continuous tests separate the two closed sets of the compact metric sphere. -/
theorem measure_closed_le_liminf_open {μ : FiniteMeasure (Sphere n)} {s : ℕ → FiniteMeasure (Sphere n)}
    (hs : Tendsto s atTop (𝓝 μ)) {C U : Set (Sphere n)} (hc : IsClosed C)
    (hu : IsOpen U) (hsub : C ⊆ U) :
    (μ : Measure _) C ≤ liminf (fun j => (s j : Measure _) U) atTop := by
  obtain ⟨g,hzero,hone,hg⟩ := exists_continuous_zero_one_of_isClosed hu.isClosed_compl hc
    (Set.disjoint_left.mpr (fun x hx hy => hx (hsub hy)))
  let f : C(Sphere n,ℝ≥0) := ⟨fun x => (g x).toNNReal,continuous_real_toNNReal.comp g.continuous⟩
  have lo : (μ : Measure _) C ≤ ∫⁻ x, (f x : ℝ≥0∞) ∂(μ : Measure _) := by
    rw [← lintegral_indicator_one hc.measurableSet]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ C
    · have e : g x = 1 := hone hx
      simp [Set.indicator_of_mem hx,f,e]
    · simp [Set.indicator_of_notMem hx]
  have hi (ν : FiniteMeasure (Sphere n)) : (∫⁻ x, (f x : ℝ≥0∞) ∂(ν : Measure _)) ≤ (ν : Measure _) U := by
    rw [← lintegral_indicator_one hu.measurableSet]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      change ((g x).toNNReal : ℝ≥0∞) ≤ 1
      exact_mod_cast (show (g x).toNNReal ≤ 1 by simpa using Real.toNNReal_mono (hg x).2)
    · have e : g x = 0 := hzero hx
      simp [Set.indicator_of_notMem hx,f,e]
  have ht := ((FiniteMeasure.continuous_lintegral_continuousMap f).tendsto μ).comp hs
  exact lo.trans (ht.liminf_eq.symm.le.trans (liminf_le_liminf (Eventually.of_forall fun j => hi (s j))))

/-- For polytopes the ordinary chart mass on a measurable chart region is
the weighted spherical area measure of its image. -/
theorem polytopal_chart_measure {m : ℕ} (i : Fin (m+2)) (P : Body (m+2)) (hp : IsPolytope P)
    (D : Set (Space (m+1))) (hD : MeasurableSet (gnomonic i '' D)) :
    volume (euclideanSlopes (chartFunction i P) D) =
      (chartWeightedMeasure i (mixedAreaMeasure (fun _ : Fin (m+1) => P)) : Measure _) (gnomonic i '' D) := by
  classical
  obtain ⟨S,hμ,mass⟩ := polytopal_diagonal_chart_mass i P hp
  let G := gnomonic i '' D
  let w (u : Sphere (m+2)) := bodyVolume (projectedFace P u)
  let f (u : Sphere (m+2)) : ℝ≥0∞ := chartWeight i u
  have finiteSlope : volume (euclideanSlopes (chartFunction i P) D) ≠ ⊤ := by
    apply (measure_mono (t := (project i P : Set _)) _).trans_lt (project i P).isCompact.measure_lt_top |>.ne
    rintro p ⟨x,_,hx⟩
    obtain ⟨z,hz,e⟩ := (subgrad_chartFunction_iff i P x p).mp hx
    exact ⟨z,hz.1,e⟩
  apply (ENNReal.toReal_eq_toReal_iff' finiteSlope (measure_ne_top _ _)).mp
  change mongeAmpereMass univ D (chartFunction i P) = ((mixedAreaMeasure (fun _ : Fin (m+1) => P) :
    Measure _).withDensity f G).toReal
  rw [mass D,hμ,withDensity_apply _ hD,← lintegral_indicator hD,weightedAtoms,lintegral_finsetSum_measure]
  simp_rw [lintegral_smul_measure,lintegral_dirac,ENNReal.smul_def,smul_eq_mul]
  rw [ENNReal.toReal_sum (fun u _ => ENNReal.mul_ne_top ENNReal.coe_ne_top (by
    change G.indicator f u ≠ ⊤
    by_cases hu : u ∈ G <;> simp [Set.indicator,hu,f]))]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : u ∈ G
  · have neg : u.val i < 0 := by obtain ⟨x,_,rfl⟩ := hu; exact (gnomonicHomeomorph i x).property
    have pos : 0 ≤ w u := ENNReal.toReal_nonneg
    change G.indicator _ u = _
    rw [Set.indicator_of_mem hu,Set.indicator_of_mem hu,ENNReal.toReal_mul]
    change -u.val i * w u = ((w u).toNNReal : ℝ) * ((-u.val i).toNNReal : ℝ)
    rw [Real.coe_toNNReal _ pos,Real.coe_toNNReal _ (neg_pos.mpr neg).le,mul_comm]
  · change G.indicator _ u = _
    rw [Set.indicator_of_notMem hu,Set.indicator_of_notMem hu,mul_zero,ENNReal.toReal_zero]

end AFEquality.Extrusion
