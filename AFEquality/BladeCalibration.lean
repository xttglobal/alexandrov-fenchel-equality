/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BladeLocalization

/-! Construction of a single continuous intrinsic function for all
finite-support block slices whose restriction factors through projection. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory Filter
open scoped RealInnerProductSpace NNReal ENNReal Topology
variable {n q : ℕ}

theorem continuous_varying_spherical_integral {X : Type*} [TopologicalSpace X] (f : X → C(Sphere n,ℝ))
    (μ : X → FiniteMeasure (Sphere n)) (hf : Continuous f) (hm : Continuous μ) :
    Continuous (fun x => ∫ w, f x w ∂(μ x)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have upper (y : X) : ‖(∫ w, f y w ∂(μ y))-(∫ w, f x w ∂(μ y))‖ ≤ ‖f y-f x‖*((μ y).mass : ℝ) := by
    have integrable (F : C(Sphere n,ℝ)) : Integrable F (μ y) :=
      F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub (integrable _) (integrable _)]
    have h := norm_integral_le_of_norm_le_const (μ:=(μ y).toMeasure)
      (Filter.Eventually.of_forall (fun w => ContinuousMap.norm_coe_le_norm (f y-f x) w))
    simpa [Measure.real,← FiniteMeasure.ennreal_mass] using h
  have fn : Tendsto (fun y => ‖f y-f x‖) (𝓝 x) (𝓝 0) := by
    simpa using ((hf.continuousAt (x:=x)).sub (continuousAt_const (y:=f x))).norm.tendsto
  have mn : Continuous (fun y => ((μ y).mass : ℝ)) := NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp hm)
  have small := squeeze_zero (fun y => norm_nonneg _) upper (by simpa using fn.mul mn.continuousAt)
  have diff := tendsto_zero_iff_norm_tendsto_zero.mpr small
  have base := ((FiniteMeasure.continuous_integral_continuousMap (f x)).comp hm).continuousAt (x:=x)
  change Tendsto _ (𝓝 x) (𝓝 _)
  simpa using diff.add base

private theorem h_origin_segment (x y : Space n) : h (segmentBody 0 y) x = max 0 ⟪x,y⟫ := by
  let K := segmentBody (0 : Space n) y
  have base : 0 ≤ h K x := by simpa [h] using le_support K (innerSL ℝ x) (left_mem_segment ℝ (0:Space n) y)
  have tip : ⟪x,y⟫ ≤ h K x := le_support K (innerSL ℝ x) (right_mem_segment ..)
  refine le_antisymm ((support_le K _).mpr ?_) (max_le base tip)
  intro v hv
  change v ∈ segment ℝ 0 y at hv
  rw [segment_eq_image] at hv
  obtain ⟨t,ht,rfl⟩ := hv
  change ⟪x,(1-t) • (0:Space n)+t • y⟫ ≤ max 0 ⟪x,y⟫
  rw [smul_zero,zero_add,real_inner_smul_right]
  rcases le_total ⟪x,y⟫ 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos ht.1 h).trans (le_max_left ..)
  · exact (mul_le_of_le_one_left h ht.2).trans (le_max_right ..)

def calibrationMeasure (S : Submodule ℝ (Space (q+n+1))) (s : Module.finrank ℝ S = n+1)
    (R : Fin q → Body (q+n+1)) (z : Sphere (n+1)) := blockArea S s R (fun _ => bladeDisk z)

theorem continuous_calibrationMeasure (S : Submodule ℝ (Space (q+n+1))) (s : Module.finrank ℝ S = n+1)
    (R : Fin q → Body (q+n+1)) : Continuous (calibrationMeasure S s R) := by
  apply (continuous_mixedArea_family mixedAreaMeasure mixedAreaMeasure_represents).comp
  apply continuous_pi
  intro j
  have inc : Isometry (includeBody S s) := Isometry.of_dist_eq (fun K L => by
    rw [← ConvexBody.hausdorffDist_coe,← ConvexBody.hausdorffDist_coe]
    exact Metric.hausdorffDist_image (includeCoordinates S s).isometry)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.append_left]
    exact continuous_const
  · simp only [Fin.append_right,Function.comp_apply]
    exact inc.continuous.comp continuous_bladeDisk

def coordinateTest (S : Submodule ℝ (Space (q+n+1))) (s : Module.finrank ℝ S = n+1)
    (z : Sphere (n+1)) : C(Sphere (q+n+1),ℝ) :=
  ⟨bladeCoordinate S s z,continuous_const.max (continuous_const.inner
    ((orthogonalCoordinates S s).continuous_of_finiteDimensional.comp continuous_subtype_val))⟩

theorem continuous_coordinateTest (S : Submodule ℝ (Space (q+n+1))) (s : Module.finrank ℝ S = n+1) :
    Continuous (coordinateTest S s) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_const.max ((continuous_subtype_val.comp continuous_fst).inner
    ((orthogonalCoordinates S s).continuous_of_finiteDimensional.comp (continuous_subtype_val.comp continuous_snd)))

theorem disk_coordinate_square_pos (S : Submodule ℝ (Space (q+n+1))) (s : Module.finrank ℝ S = n+1)
    (c : Module.finrank ℝ Sᗮ = q) (R : Fin q → Body (q+n+1)) (pos : 0 < mixedVolume (orthogonalBody Sᗮ c ∘ R))
    (z : Sphere (n+1)) : 0 < ∫ w, (coordinateTest S s z w)^2 ∂(calibrationMeasure S s R z) := by
  let F := coordinateTest S s z
  let μ := calibrationMeasure S s R z
  let K := segmentBody 0 z.val
  let A := fun _ : Fin n => bladeDisk z
  have eq : ∀ w, sphereSupport (includeBody S s K) w = F w := by
    intro w
    change h (includeBody S s K) w.val = max 0 ⟪z.val,orthogonalCoordinates S s w.val⟫
    rw [h_includeBody,h_origin_segment,real_inner_comm]
  have pairing := block_volume_test S s c R A K
  have posvol := mul_pos (positive_disk_segment z) pos
  have posA := pos_of_mul_pos_right (pairing ▸ posvol) (by positivity)
  have mean : 0 < ∫ w, F w ∂μ := by
    calc
      0 < ((q+n+1:ℕ):ℝ)*mixedVolume (Fin.cons (includeBody S s K) (Fin.append R (includeBody S s ∘ A))) := mul_pos (by positivity) posA
      _ = ∫ w, sphereSupport (includeBody S s K) w ∂μ := ((mixedAreaMeasure_represents _).2 _).symm
      _ = ∫ w, F w ∂μ := integral_congr_ae (Filter.Eventually.of_forall eq)
  have integrable := (F.continuous.pow 2).integrable_of_hasCompactSupport (μ:=μ.toMeasure) (HasCompactSupport.of_compactSpace _)
  apply lt_of_le_of_ne (integral_nonneg (fun _ => sq_nonneg _))
  intro van
  have ae := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall (fun w => sq_nonneg (F w))) integrable).mp van.symm
  apply mean.ne'
  exact integral_eq_zero_of_ae (ae.mono (fun w hw => sq_eq_zero_iff.mp hw))

def calibratedValue (S : Submodule ℝ (Space (q+n+1))) (s : Module.finrank ℝ S = n+1)
    (R : Fin q → Body (q+n+1)) (g : C(Sphere (q+n+1),ℝ)) (z : Sphere (n+1)) : ℝ :=
  (∫ w, coordinateTest S s z w * g w ∂(calibrationMeasure S s R z)) /
    (∫ w, (coordinateTest S s z w)^2 ∂(calibrationMeasure S s R z))

theorem continuous_calibratedValue (S : Submodule ℝ (Space (q+n+1))) (s : Module.finrank ℝ S = n+1)
    (c : Module.finrank ℝ Sᗮ = q) (R : Fin q → Body (q+n+1)) (pos : 0 < mixedVolume (orthogonalBody Sᗮ c ∘ R))
    (g : C(Sphere (q+n+1),ℝ)) : Continuous (calibratedValue S s R g) := by
  exact (continuous_varying_spherical_integral (fun z => coordinateTest S s z*g) _
    ((continuous_coordinateTest S s).mul continuous_const) (continuous_calibrationMeasure S s R)).div
    (continuous_varying_spherical_integral (fun z => (coordinateTest S s z)^2) _
      ((continuous_coordinateTest S s).pow 2) (continuous_calibrationMeasure S s R))
    (fun z => (disk_coordinate_square_pos S s c R pos z).ne')

set_option maxHeartbeats 1200000 in
/-- The calibrating value is the coefficient of any homogeneous restriction
on the specified positive blade of a polytopal block measure. -/
theorem calibratedValue_of_slice (S : Submodule ℝ (Space (q+(n+1)+1))) (s : Module.finrank ℝ S = n+2)
    (c : Module.finrank ℝ Sᗮ = q) (R : Fin q → Body (q+(n+1)+1)) (pos : 0 < mixedVolume (orthogonalBody Sᗮ c ∘ R))
    (A : Fin (n+1) → Body (n+2)) (finite : (mixedAreaMeasure A).toMeasure.support.Finite)
    (g : C(Sphere (q+(n+1)+1),ℝ)) (z : Sphere (n+2)) (mem : z ∈ (mixedAreaMeasure A).toMeasure.support)
    (t : ℝ) (on : ∀ w ∈ (blockArea S s R A).toMeasure.support, w ∈ positiveBlade S s z → g w=t*coordinateTest S s z w) :
    calibratedValue S s R g z = t := by
  let D := fun _ : Fin (n+1) => bladeDisk z
  let α := (mixedAreaMeasure A).toMeasure
  let δ := (mixedAreaMeasure D).toMeasure
  let μ := (blockArea S s R A).toMeasure
  let ν := (calibrationMeasure S s R z).toMeasure
  let b := (α {z}).toNNReal
  let a := (δ {z}).toNNReal
  let U := positiveBlade S s z
  let F := coordinateTest S s z
  have ms : MeasurableSet U := measurableSet_positiveBlade S s z
  have bpos : 0 < b := ENNReal.toNNReal_pos (atom_positive_of_finite_support _ finite mem).ne' (measure_ne_top _ _)
  have fd : δ.support.Finite := ((finite_singleton (oppositeRay z)).insert z).subset (disk_support_poles z)
  have eq : (a • μ).restrict U = (b • ν).restrict U := matched_restriction S s c R A D finite fd z a b (by
    change (a:ℝ≥0∞)*α {z}=(b:ℝ≥0∞)*δ {z}
    rw [show (a:ℝ≥0∞)=δ {z} from ENNReal.coe_toNNReal (measure_ne_top _ _),
      show (b:ℝ≥0∞)=α {z} from ENNReal.coe_toNNReal (measure_ne_top _ _),mul_comm])
  have localEq : ∀ᵐ w ∂ν.restrict U, g w=t*F w := by
    apply (Measure.ae_smul_measure_iff bpos.ne').mp
    rw [← Measure.restrict_smul,← eq,Measure.restrict_smul]
    apply Measure.ae_smul_measure _ a
    filter_upwards [ae_restrict_of_ae (Measure.support_mem_ae (μ:=μ)),ae_restrict_mem (μ:=μ) ms] with w hw inU
    exact on w hw inU
  have full : ∀ᵐ w ∂ν, F w*g w = t*(F w)^2 := by
    filter_upwards [(ae_restrict_iff' ms).mp localEq,Measure.support_mem_ae (μ:=ν)] with w h ws
    by_cases null : F w = 0
    · simp [null]
    · have positive : 0 < F w := lt_of_le_of_ne (le_max_left ..) (Ne.symm null)
      rw [h (positive_disk_coordinate_on_blade S s c R z w ws positive)]
      ring
  apply (div_eq_iff (disk_coordinate_square_pos S s c R pos z).ne').mpr
  exact (integral_congr_ae full).trans (integral_const_mul t _)

end AFEquality.SubspaceProduct
