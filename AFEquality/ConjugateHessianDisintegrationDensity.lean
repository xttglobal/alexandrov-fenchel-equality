/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ConjugateHessianDisintegrationChart
import AFEquality.MixedHessianDensityMatrix
import AFEquality.PolarPairAnnihilationAlgebra
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-! A common label measure for the two endpoint Hessians of the affine pencil. -/

noncomputable section
namespace AFEquality.ConjugateHessianDisintegration
open Set MeasureTheory Matrix Extrusion Extrusion.WallLeaf
open scoped Topology ENNReal

variable {K : Set (Space 2)}
local notation "Mat" => PolarPair.Mat 2

/-- The image on primal labels of an endpoint Hessian, restricted to the common slope chart. -/
def endpoint (W : MixedChartWindow 2) (j : Fin 3) (S : Slice K) (g : Space 2 → Space 2)
    (G : Set (Space 2)) (a b : Fin 2) : SignedMeasure (Space 2) :=
  ((dualHessian W j S a b).restrict G).map g

def endpointTrace (W : MixedChartWindow 2) (j : Fin 3) (S : Slice K) (g : Space 2 → Space 2)
    (G : Set (Space 2)) : Measure (Space 2) :=
  ((W.traceMass j (fun _ => dualEntry W S)).restrict G).map g

instance (W : MixedChartWindow 2) (j : Fin 3) (S : Slice K) (g : Space 2 → Space 2)
    (G : Set (Space 2)) : IsFiniteMeasure (endpointTrace W j S g G) := by
  unfold endpointTrace
  infer_instance

def labelMeasure (W : MixedChartWindow 2) (j : Fin 3) (L R : Slice K) (g : Space 2 → Space 2)
    (G : Set (Space 2)) : Measure (Space 2) :=
  endpointTrace W j L g G + endpointTrace W j R g G

instance (W : MixedChartWindow 2) (j : Fin 3) (L R : Slice K) (g : Space 2 → Space 2)
    (G : Set (Space 2)) : IsFiniteMeasure (labelMeasure W j L R g G) := by
  unfold labelMeasure
  infer_instance

theorem endpoint_apply (W : MixedChartWindow 2) (j : Fin 3) (S : Slice K) {g : Space 2 → Space 2}
    (mg : Measurable g) {G : Set (Space 2)} (mG : MeasurableSet G) (a b : Fin 2)
    {D : Set (Space 2)} (ms : MeasurableSet D) :
    endpoint W j S g G a b D = dualHessian W j S a b (g ⁻¹' D ∩ G) := by
  rw [endpoint,VectorMeasure.map_apply _ mg ms,VectorMeasure.restrict_apply _ mG (mg ms)]

private theorem trace_apply (W : MixedChartWindow 2) (j : Fin 3) (S : Slice K) {g : Space 2 → Space 2}
    (mg : Measurable g) {G D : Set (Space 2)} (ms : MeasurableSet D) :
    (endpointTrace W j S g G).real D = (W.traceMass j (fun _ => dualEntry W S)).real (g ⁻¹' D ∩ G) := by
  rw [endpointTrace,Measure.real,Measure.map_apply mg ms,Measure.restrict_apply (mg ms)]; rfl

theorem endpoint_dom (W : MixedChartWindow 2) (j : Fin 3) (S : Slice K)
    {g : Space 2 → Space 2} (mg : Measurable g) {G : Set (Space 2)} (mG : MeasurableSet G)
    (a b : Fin 2) {D : Set (Space 2)} (ms : MeasurableSet D) :
    |endpoint W j S g G a b D| ≤ 2*(endpointTrace W j S g G).real D := by
  rw [endpoint_apply W j S mg mG a b ms,trace_apply W j S mg ms]
  let T := W.mixedHessianTensor j (fun _ => dualEntry W S)
  have bound (a b : Fin 2) : |T (WallEdge.axis a) (WallEdge.axis b) (g ⁻¹' D ∩ G)| ≤ (W.traceMass j (fun _ => dualEntry W S)).real (g ⁻¹' D ∩ G) := W.mixedHessianTensor_abs_le_trace j (fun _ => dualEntry W S) a b ((mg ms).inter mG)
  fin_cases a <;> fin_cases b <;>
    simp [dualHessian,planarHessian,WallEdge.cofactor,planarCofactor,abs_mul] <;> dsimp [T] at bound <;>
    first | linarith only [bound 0 0] | linarith only [bound 1 1] | linarith only [bound 1 0] | linarith only [bound 0 1]

private theorem endpoint_trace_eq (W : MixedChartWindow 2) (j : Fin 3) (S : Slice K)
    {g : Space 2 → Space 2} (mg : Measurable g) {G : Set (Space 2)} (mG : MeasurableSet G)
    {D : Set (Space 2)} (ms : MeasurableSet D) :
    endpoint W j S g G 0 0 D+endpoint W j S g G 1 1 D=2*(endpointTrace W j S g G).real D := by
  rw [endpoint_apply W j S mg mG 0 0 ms,endpoint_apply W j S mg mG 1 1 ms,trace_apply W j S mg ms]
  have tr := congrArg (fun m : SignedMeasure (Space 2) => m (g ⁻¹' D ∩ G))
    (W.mixedHessianTensor_trace j (fun _ => dualEntry W S))
  rw [Measure.toSignedMeasure_apply_measurable ((mg ms).inter mG),Fin.sum_univ_two] at tr
  let T := W.mixedHessianTensor j (fun _ => dualEntry W S)
  let A := g ⁻¹' D ∩ G
  let q (a : Fin 2) := T (WallEdge.axis a) (WallEdge.axis a) A
  change 2*q 1+2*q 0=_
  change q 0+q 1=(W.traceMass j (fun _ => dualEntry W S)).real A at tr
  linarith only [tr]

private theorem endpoint_psd (W : MixedChartWindow 2) (j : Fin 3) (S : Slice K)
    {g : Space 2 → Space 2} (mg : Measurable g) {G : Set (Space 2)} (mG : MeasurableSet G)
    {D : Set (Space 2)} (ms : MeasurableSet D) :
    Matrix.PosSemidef (fun a b => endpoint W j S g G a b D) := by
  let B := fun _ : Fin 1 => dualEntry W S
  let A := g ⁻¹' D ∩ G
  have mA : MeasurableSet A := (mg ms).inter mG
  simp_rw [endpoint_apply W j S mg mG _ _ ms]
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · ext a b
    have h := W.mixedHessianTensor_symm j B (WallEdge.axis 0) (WallEdge.axis 1)
    fin_cases a <;> fin_cases b <;> simp [dualHessian,planarHessian,WallEdge.cofactor,planarCofactor,B] at h ⊢ <;>
      rw [h]
  · intro v
    let u : Space 2 := WithLp.toLp 2 ![-v 1,v 0]
    have h := W.mixedHessianTensor_pos j B u mA
    rw [W.tensor_coordinate_expansion] at h
    change 0 ≤ ∑ a : Fin 2, ∑ b : Fin 2, u a*u b*W.coefficient j B a b A at h
    simp [Fin.sum_univ_two,u,B,A,MixedChartWindow.coefficient,MixedChartWindow.coordinateAxis] at h
    simp [dotProduct,mulVec,Fin.sum_univ_two,dualHessian,planarHessian,WallEdge.cofactor,planarCofactor]
    unfold WallEdge.axis
    linarith only [h]

/-- The endpoint density with respect to a common finite trace measure. -/
def endpointDensity (W : MixedChartWindow 2) (j : Fin 3) (S : Slice K)
    (g : Space 2 → Space 2) (G : Set (Space 2)) (β : Measure (Space 2)) (y : Space 2) : Mat :=
  fun a b => (endpoint W j S g G a b).rnDeriv β y

theorem endpointDensity_symm (W : MixedChartWindow 2) (j : Fin 3) (S : Slice K)
    {g : Space 2 → Space 2} (mg : Measurable g) {G : Set (Space 2)} (mG : MeasurableSet G)
    (β : Measure (Space 2)) (y : Space 2) : (endpointDensity W j S g G β y).IsSymm := by
  ext a b
  have eq : endpoint W j S g G b a = endpoint W j S g G a b := by
    ext D ms
    exact (Matrix.isHermitian_iff_isSymm.mp (endpoint_psd W j S mg mG ms).isHermitian).apply a b
  exact congrArg (fun m : SignedMeasure (Space 2) => m.rnDeriv β y) eq

theorem endpointDensity_integral (W : MixedChartWindow 2) (j : Fin 3) (S : Slice K)
    {g : Space 2 → Space 2} (mg : Measurable g) {G : Set (Space 2)} (mG : MeasurableSet G)
    (β : Measure (Space 2)) [IsFiniteMeasure β] (le : endpointTrace W j S g G ≤ β)
    (a b : Fin 2) {D : Set (Space 2)} (ms : MeasurableSet D) :
    (∫ y in D, endpointDensity W j S g G β y a b ∂β) = endpoint W j S g G a b D := by
  let μ := endpoint W j S g G a b
  have rep : β.withDensityᵥ (μ.rnDeriv β) = μ := by
    apply SignedMeasure.withDensityᵥ_rnDeriv_eq
    apply VectorMeasure.AbsolutelyContinuous.mk
    intro U mU z
    have nul : β U=0 := by simpa [Measure.toENNRealVectorMeasure_apply_measurable mU] using z
    have tr : endpointTrace W j S g G U=0 := le_antisymm ((le U).trans (le_of_eq nul)) (zero_le)
    have h := endpoint_dom W j S mg mG a b mU
    simpa [μ,Measure.real,tr] using h
  calc
    _ = β.withDensityᵥ (μ.rnDeriv β) D :=
      (withDensityᵥ_apply (f:=μ.rnDeriv β) (SignedMeasure.integrable_rnDeriv _ _) ms).symm
    _ = _ := congrArg (fun m : SignedMeasure (Space 2) => m D) rep

theorem endpointDensity_psd (W : MixedChartWindow 2) (j : Fin 3) (S : Slice K)
    {g : Space 2 → Space 2} (mg : Measurable g) {G : Set (Space 2)} (mG : MeasurableSet G)
    (β : Measure (Space 2)) [IsFiniteMeasure β] (le : endpointTrace W j S g G ≤ β) :
    ∀ᵐ y ∂β, (endpointDensity W j S g G β y).PosSemidef := by
  let E := endpointDensity W j S g G β
  have ig (a b : Fin 2) : Integrable (fun y => E y a b) β := SignedMeasure.integrable_rnDeriv _ _
  have eval (a b : Fin 2) {D : Set (Space 2)} (ms : MeasurableSet D) :
      (∫ y in D, E y a b ∂β) = endpoint W j S g G a b D :=
    endpointDensity_integral W j S mg mG β le a b ms
  let F (v : Fin 2 → ℝ) (y : Space 2) := ∑ a, ∑ b, (v a*v b)*E y a b
  have nn (v : Fin 2 → ℝ) : ∀ᵐ y ∂β, 0 ≤ F v y := by
    have row (a b : Fin 2) := (ig a b).const_mul (v a*v b)
    apply ae_nonneg_of_forall_setIntegral_nonneg
    · exact integrable_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => row a b))
    · intro D ms _
      change 0 ≤ ∫ y in D, ∑ a, ∑ b, (v a*v b)*E y a b ∂β
      rw [integral_finsetSum _ (fun a _ => (integrable_finsetSum _ (fun b _ => row a b)).integrableOn)]
      simp_rw [integral_finsetSum _ (fun b _ => (row _ b).integrableOn),integral_const_mul,eval _ _ ms]
      have h := (endpoint_psd W j S mg mG ms).dotProduct_mulVec_nonneg v
      simpa [dotProduct,mulVec,Finset.mul_sum,mul_add,mul_comm,mul_left_comm,mul_assoc] using h
  obtain ⟨A,count,dense⟩ := TopologicalSpace.exists_countable_dense (Fin 2 → ℝ)
  have all := (ae_ball_iff count).mpr (fun v _ => nn v)
  filter_upwards [all] with y hy
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · exact Matrix.isHermitian_iff_isSymm.mpr (endpointDensity_symm W j S mg mG β y)
  · intro v
    have cont : Continuous (fun u => F u y) := by dsimp [F]; fun_prop
    have z := closure_minimal hy (isClosed_le continuous_const cont) (dense v)
    change 0 ≤ F v y at z
    simpa [F,E,dotProduct,mulVec,Finset.mul_sum,mul_add,mul_comm,mul_left_comm,mul_assoc] using z

/-- Endpoint normalization by their common trace measure. For this choice of β
the sum of the two density traces is exactly two. -/
theorem endpointDensity_totalTrace (W : MixedChartWindow 2) (j : Fin 3) (L R : Slice K)
    {g : Space 2 → Space 2} (mg : Measurable g) {G : Set (Space 2)} (mG : MeasurableSet G) :
    let β := labelMeasure W j L R g G
    ∀ᵐ y ∂β, (endpointDensity W j L g G β y).trace + (endpointDensity W j R g G β y).trace = 2 := by
  let β := labelMeasure W j L R g G
  let E (S : Slice K) := endpointDensity W j S g G β
  have ig (S : Slice K) (a : Fin 2) : Integrable (fun y => E S y a a) β := SignedMeasure.integrable_rnDeriv _ _
  have tr (S : Slice K) : Integrable (fun y => (E S y).trace) β := integrable_finsetSum _ (fun a _ => ig S a)
  change (fun y => (E L y).trace+(E R y).trace) =ᵐ[β] (fun _ => (2:ℝ))
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ ((tr L).add (tr R)) (integrable_const 2)
  intro D ms _
  have total (S : Slice K) (le : endpointTrace W j S g G ≤ β) :
      (∫ y in D, (E S y).trace ∂β) = 2*(endpointTrace W j S g G).real D := by
    simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two]
    rw [integral_add (ig S 0).integrableOn (ig S 1).integrableOn,
      endpointDensity_integral W j S mg mG β le 0 0 ms,endpointDensity_integral W j S mg mG β le 1 1 ms]
    exact endpoint_trace_eq W j S mg mG ms
  simp only [Pi.add_apply]
  rw [integral_add (tr L).integrableOn (tr R).integrableOn,total L (Measure.le_add_right le_rfl),
    total R (Measure.le_add_left le_rfl),setIntegral_const,smul_eq_mul]
  change _ = (_+_ : Measure (Space 2)).real D*2
  rw [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _)]
  ring

def intercept (L R : Mat) : Mat := (1/2:ℝ) • (L+R)
def slope (a : ℝ) (L R : Mat) : Mat := (2*a)⁻¹ • (R-L)

theorem pencil_value {a : ℝ} (ha : 0 < a) (L R : Mat) (s : ℝ) :
    intercept L R+s • slope a L R=((a-s)/(2*a)) • L+((a+s)/(2*a)) • R := by
  ext i j
  simp only [intercept,slope,Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  field_simp [ha.ne']
  <;> ring

theorem pencil_positive {a : ℝ} (ha : 0 < a) {L R : Mat} (hl : L.PosSemidef) (hr : R.PosSemidef)
    (trace : L.trace+R.trace=2) (s : ℝ) (hs : s ∈ Ioo (-a) a) :
    (intercept L R+s • slope a L R).PosSemidef ∧ 0 < (intercept L R+s • slope a L R).trace := by
  have l : 0 < (a-s)/(2*a) := div_pos (sub_pos.mpr hs.2) (by positivity)
  have r : 0 < (a+s)/(2*a) := div_pos (by linarith [hs.1]) (by positivity)
  rw [pencil_value ha]
  refine ⟨(hl.smul l.le).add (hr.smul r.le),?_⟩
  rw [trace_add,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul]
  rcases lt_or_eq_of_le hl.trace_nonneg with pos | zero
  · exact add_pos_of_pos_of_nonneg (mul_pos l pos) (mul_nonneg r.le hr.trace_nonneg)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg l.le hl.trace_nonneg) (mul_pos r (by linarith))

end AFEquality.ConjugateHessianDisintegration
