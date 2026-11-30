/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BladeCalibration

/-! Continuous homogeneous simultaneous gluing of intrinsic signed
functions on all finite-support positive block measures. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology
variable {n q : ℕ}

def radialValue (f : C(Sphere n,ℝ)) (x : Space n) : ℝ :=
  if h : x = 0 then 0 else ‖x‖*f (unitDirection x h)

@[simp] theorem radialValue_zero (f : C(Sphere n,ℝ)) : radialValue f 0 = 0 := dif_pos rfl

theorem continuous_radialValue (f : C(Sphere n,ℝ)) : Continuous (radialValue f) := by
  classical
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hz : x = 0
  · subst x
    rw [ContinuousAt,radialValue_zero,tendsto_zero_iff_norm_tendsto_zero]
    have major : ∀ x : Space n, ‖radialValue f x‖ ≤ ‖x‖*‖f‖ := by
      intro x
      by_cases h : x=0
      · simp [h]
      · rw [radialValue,dif_neg h,norm_mul,Real.norm_of_nonneg (norm_nonneg x)]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg x)
    have vanish : Tendsto (fun x : Space n => ‖x‖*‖f‖) (𝓝 0) (𝓝 0) := by
      simpa only [norm_zero,zero_mul] using ((continuous_norm.tendsto (0:Space n)).mul_const ‖f‖)
    exact squeeze_zero (fun _ => norm_nonneg _) major vanish
  · let u := unitDirection x hz
    let U := fun y : Space n => if h : y=0 then u else unitDirection y h
    have away : ∀ᶠ y in 𝓝 x, y ≠ 0 := isClosed_singleton.isOpen_compl.mem_nhds hz
    have uc : ContinuousAt U x := by
      rw [ContinuousAt,tendsto_subtype_rng]
      have cv : ContinuousAt (fun y : Space n => ‖y‖⁻¹ • y) x :=
        (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hz)).smul continuousAt_id
      have equal : (fun y => (U y).val) =ᶠ[𝓝 x] (fun y : Space n => ‖y‖⁻¹ • y) := away.mono (fun _ hy => by simp [U,hy,unitDirection,NormedSpace.normalize])
      simpa [U,hz,unitDirection,NormedSpace.normalize] using cv.tendsto.congr' equal.symm
    apply (continuous_norm.continuousAt.mul (f.continuous.continuousAt.comp uc)).congr_of_eventuallyEq
    exact away.mono fun _ hy => by simp [radialValue,U,hy]

/-- All local pairs are replaced simultaneously by one continuous intrinsic
function. The function depends only on the complementary references and the
ambient continuous function. -/
theorem universal_finite_block_gluing (S : Submodule ℝ (Space (q+(n+1)+1))) (s : Module.finrank ℝ S = n+2)
    (c : Module.finrank ℝ Sᗮ = q) (R : Fin q → Body (q+(n+1)+1)) (pos : 0 < mixedVolume (orthogonalBody Sᗮ c ∘ R))
    (g : C(Sphere (q+(n+1)+1),ℝ)) :
    ∃ f : C(Sphere (n+2),ℝ), ∀ (A : Fin (n+1) → Body (n+2)),
      (mixedAreaMeasure A).toMeasure.support.Finite → ∀ M N : Body (n+2),
      (∀ w ∈ (blockArea S s R A).toMeasure.support,
        g w = h M (orthogonalCoordinates S s w.val) - h N (orthogonalCoordinates S s w.val)) →
      ∀ w ∈ (blockArea S s R A).toMeasure.support, g w=radialValue f (orthogonalCoordinates S s w.val) := by
  let f : C(Sphere (n+2),ℝ) := ⟨calibratedValue S s R g,continuous_calibratedValue S s c R pos g⟩
  refine ⟨f,fun A finite M N localEq w hw => ?_⟩
  let x := orthogonalCoordinates S s w.val
  change g w=radialValue f x
  have forW := localEq w hw
  change g w=h M x-h N x at forW
  by_cases hx : x=0
  · have hzero (P : Body (n+2)) : h P 0 = 0 := by simpa using h_smul_normal P (0 : Space (n+2)) (c:=0) le_rfl
    simpa [hx,hzero] using forW
  let z := unitDirection x hx
  have repr : ‖x‖ • z.val = x := NormedSpace.norm_smul_normalize x
  have on : w ∈ positiveBlade S s z := ⟨‖x‖,norm_pos_iff.mpr hx,repr.symm⟩
  have mem : z ∈ (mixedAreaMeasure A).toMeasure.support := by
    by_contra off
    exact Set.disjoint_left.mp (no_blade_outside_support S s c R A finite z off) on hw
  have calibrated : f z = h M z.val-h N z.val := calibratedValue_of_slice S s c R pos A finite g z mem _
    (fun u hu bu => by
      obtain ⟨a,ha,eq⟩ := bu
      rw [localEq u hu,eq,h_smul_normal M _ ha.le,h_smul_normal N _ ha.le]
      change _ = _*bladeCoordinate S s z u
      rw [bladeCoordinate_of_ray S s z u a ha eq]
      ring)
  rw [radialValue,dif_neg hx]
  change g w=‖x‖*f z
  rw [calibrated,forW]
  calc h M x-h N x = h M (‖x‖ • z.val)-h N (‖x‖ • z.val) := by rw [repr]
       _ = _ := by rw [h_smul_normal M _ (norm_nonneg _),h_smul_normal N _ (norm_nonneg _),mul_sub]

/-- On a single polytopal block measure the universal continuous
intrinsic function can be represented by a polytopal pair. -/
theorem interpolate_radial_on_block (S : Submodule ℝ (Space (q+n+1))) (s : Module.finrank ℝ S = n+1)
    (c : Module.finrank ℝ Sᗮ = q) (R : Fin q → Body (q+n+1)) (A : Fin n → Body (n+1))
    (finite : (mixedAreaMeasure A).toMeasure.support.Finite) (f : C(Sphere (n+1),ℝ)) :
    ∃ M N : Body (n+1), IsPolytope M ∧ IsPolytope N ∧ ∀ w ∈ (blockArea S s R A).toMeasure.support,
      radialValue f (orthogonalCoordinates S s w.val) =
        h (includeBody S s M) w.val-h (includeBody S s N) w.val := by
  classical
  obtain ⟨M,N,pM,pN,val⟩ := interpolate_finite_support_values finite.toFinset f
  refine ⟨M,N,pM,pN,fun w hw => ?_⟩
  rw [h_includeBody,h_includeBody]
  let x := orthogonalCoordinates S s w.val
  change radialValue f x = h M x - h N x
  by_cases hx : x=0
  · have zero (P : Body (n+1)) : h P 0=0 := by simpa using h_smul_normal P (0 : Space (n+1)) (c:=0) le_rfl
    simp [hx,zero]
  let z := unitDirection x hx
  have repr : ‖x‖ • z.val = x := NormedSpace.norm_smul_normalize x
  have mem : z ∈ (mixedAreaMeasure A).toMeasure.support := by
    by_contra off
    exact Set.disjoint_left.mp (no_blade_outside_support S s c R A finite z off)
      (show w ∈ positiveBlade S s z from ⟨_,norm_pos_iff.mpr hx,repr.symm⟩) hw
  have v := val z (finite.mem_toFinset.mpr mem)
  rw [radialValue,dif_neg hx]
  calc ‖x‖*f z = ‖x‖*(h M z.val - h N z.val) := congrArg (‖x‖*·) v.symm
       _ = h M (‖x‖ • z.val)-h N (‖x‖ • z.val) := by rw [h_smul_normal M _ (norm_nonneg _),h_smul_normal N _ (norm_nonneg _),mul_sub]
       _ = _ := by rw [repr]

end AFEquality.SubspaceProduct
