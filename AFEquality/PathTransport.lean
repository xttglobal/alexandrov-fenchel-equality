/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.Geometry
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Stochastic

/-! Finite moment estimates for the reverse transport on facet normals. -/

noncomputable section
open Finset
open scoped RealInnerProductSpace NNReal
namespace AFEquality

variable {ι : Type*} [Fintype ι]

/-- Compose the one-step kernels in reverse chronological order. The
same matrix carries all test vectors forward and the terminal mass
backward, including for the empty path. -/
theorem exists_endpoint_transport_kernel [DecidableEq ι] (N : ℕ)
    (P : ℕ → Matrix ι ι ℝ) (mass : ℕ → ι → ℝ)
    (stoch : ∀ s < N, P s ∈ Matrix.rowStochastic ℝ ι)
    (step : ∀ s < N, Matrix.vecMul (mass (s+1)) (P s) = mass s) :
    ∃ T ∈ Matrix.rowStochastic ℝ ι, Matrix.vecMul (mass N) T = mass 0 ∧
      ∀ b : ℕ → ι → ℝ, (∀ s < N, Matrix.mulVec (P s) (b s) = b (s+1)) →
        Matrix.mulVec T (b 0) = b N := by
  induction N with
  | zero => exact ⟨1,(Matrix.rowStochastic ℝ ι).one_mem,by simp,fun b _ => by simp⟩
  | succ k ih =>
    obtain ⟨T,hT,hMass,hTest⟩ := ih (fun s hs => stoch s (Nat.lt_succ_of_lt hs))
      (fun s hs => step s (Nat.lt_succ_of_lt hs))
    refine ⟨P k * T,(Matrix.rowStochastic ℝ ι).mul_mem (stoch k (Nat.lt_succ_self k)) hT,
      ?_,fun b hb => ?_⟩
    · rw [← Matrix.vecMul_vecMul,step k (Nat.lt_succ_self k),hMass]
    · rw [← Matrix.mulVec_mulVec,hTest b (fun s hs => hb s (Nat.lt_succ_of_lt hs)),
        hb k (Nat.lt_succ_self k)]

private theorem barycentric_displacement {n : ℕ} (p : ι → ℝ) (x : ι → Space n)
    (y : Space n) (row : ∑ i, p i = 1) (mean : ∑ i, p i • x i = y) :
    ∑ i, p i * ‖x i - y‖^2 = (∑ i, p i * ‖x i‖^2) - ‖y‖^2 := by
  have moment : ∑ i, p i * ⟪x i,y⟫ = ‖y‖^2 := by
    calc _ = ⟪∑ i, p i • x i,y⟫ := by simp only [sum_inner,real_inner_smul_left]
         _ = _ := by rw [mean,real_inner_self_eq_norm_sq]
  calc _ = ∑ i, (p i * ‖x i‖^2 - 2 * (p i * ⟪x i,y⟫) + p i * ‖y‖^2) := by
         apply Finset.sum_congr rfl
         intro i _
         rw [norm_sub_sq_real]
         ring
       _ = _ := by
         rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
           ← Finset.sum_mul,moment,row]
         ring

private theorem row_lipschitz_error {n : ℕ} (p : ι → ℝ) (pos : ∀ i, 0 ≤ p i)
    (row : ∑ i, p i = 1) (x : ι → Space n) (y : Space n) (f : Space n → ℝ)
    {L : ℝ≥0} (lip : LipschitzWith L f) :
    ((∑ i, p i * f (x i)) - f y)^2 ≤ (L : ℝ)^2 * ∑ i, p i * ‖x i-y‖^2 := by
  let d i := f (x i) - f y
  have sum_d : ∑ i, p i * d i = (∑ i, p i * f (x i)) - f y := by
    simp only [d,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,row,one_mul]
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (r := fun i => p i * d i)
    (f := p) (g := fun i => p i * (d i)^2) Finset.univ
    (fun i _ => pos i) (fun i _ => mul_nonneg (pos i) (sq_nonneg _))
    (fun i _ => le_of_eq (by ring))
  rw [sum_d,row,one_mul] at h
  apply h.trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hb : |d i| ≤ (L : ℝ)*‖x i-y‖ := by
    simpa only [d,dist_eq_norm,Real.norm_eq_abs] using lip.dist_le_mul (x i) y
  have hs := pow_le_pow_left₀ (abs_nonneg (d i)) hb 2
  rw [sq_abs,mul_pow] at hs
  exact (mul_le_mul_of_nonneg_left hs (pos i)).trans_eq (by ring)

theorem path_transport_displacement {n : ℕ} {κ : Type*} [Fintype κ]
    (p : κ → ι → ℝ) (row : ∀ j, ∑ i, p j i = 1) (μ : ι → ℝ) (ν : κ → ℝ)
    (marginal : ∀ i, ∑ j, ν j * p j i = μ i)
    (x : ι → Space n) (y : κ → Space n) (mean : ∀ j, ∑ i, p j i • x i = y j) :
    ∑ j, ν j * ∑ i, p j i * ‖x i-y j‖^2 =
      (∑ i, μ i * ‖x i‖^2) - ∑ j, ν j * ‖y j‖^2 := by
  have second : ∑ j, ν j * ∑ i, p j i * ‖x i‖^2 = ∑ i, μ i * ‖x i‖^2 := by
    simp_rw [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul,marginal]
  calc _ = ∑ j, ν j * ((∑ i, p j i * ‖x i‖^2) - ‖y j‖^2) :=
         Finset.sum_congr rfl fun j _ => congrArg (fun z => ν j * z)
           (barycentric_displacement (p j) x (y j) (row j) (mean j))
       _ = _ := by
         simp_rw [mul_sub]
         rw [Finset.sum_sub_distrib,second]

/-- The endpoint form of the martingale estimate. Each row is the
conditional law of the starting point at a given endpoint. Conservation
of the column masses converts its conditional second moments into the
initial second moment. The masses need not be normalized. -/
theorem path_transport_lipschitz_variance {n : ℕ} {κ : Type*} [Fintype κ]
    (p : κ → ι → ℝ) (positive : ∀ j i, 0 ≤ p j i) (row : ∀ j, ∑ i, p j i = 1)
    (μ : ι → ℝ) (ν : κ → ℝ) (hν : ∀ j, 0 ≤ ν j)
    (marginal : ∀ i, ∑ j, ν j * p j i = μ i)
    (x : ι → Space n) (y : κ → Space n) (mean : ∀ j, ∑ i, p j i • x i = y j)
    (f : Space n → ℝ) {L : ℝ≥0} (lip : LipschitzWith L f) :
    ∑ j, ν j * ((∑ i, p j i * f (x i)) - f (y j))^2 ≤
      (L : ℝ)^2 * ((∑ i, μ i * ‖x i‖^2) - ∑ j, ν j * ‖y j‖^2) := by
  rw [← path_transport_displacement p row μ ν marginal x y mean,Finset.mul_sum]
  calc _ ≤ ∑ j, ν j * ((L : ℝ)^2 * ∑ i, p j i * ‖x i-y j‖^2) :=
         Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
           (row_lipschitz_error (p j) (positive j) (row j) x (y j) f lip) (hν j)
       _ = _ := by
         apply Finset.sum_congr rfl
         intro j _
         ring

/-- The scaled facet normals. With a mass-preserving conditional
transport that fixes linear functions in the normalized coordinates, the
decrease in the inverse-radius moment controls the transport of every
positively homogeneous Lipschitz function, with the constant of the
martingale estimate. -/
theorem path_transport_facet_estimate {n : ℕ} (u : ι → Sphere n)
    (m₀ m ρ τ v : ι → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hρ : ∀ i, 0 < ρ i) (hτ : ∀ i, 0 < τ i)
    (p : ι → ι → ℝ) (pos : ∀ j i, 0 ≤ p j i) (row : ∀ j, ∑ i, p j i = 1)
    (marginal : ∀ i, ∑ j, (m j * τ j) * p j i = m₀ i * ρ i)
    (mean : ∀ j, ∑ i, p j i • ((ρ i)⁻¹ • (u i).val) = (τ j)⁻¹ • (u j).val)
    (g : Space n → ℝ) {L : ℝ≥0} (lip : LipschitzWith L g)
    (hom : ∀ (a : ℝ) (x : Space n), 0 < a → g (a • x) = a * g x)
    (values : ∀ j, ∑ i, p j i * (g (u i).val / ρ i) = v j / τ j) :
    0 ≤ (∑ i, m₀ i / ρ i) - ∑ i, m i / τ i ∧
      ∑ j, m j * (v j - g (u j).val)^2 / τ j ≤
        (L : ℝ)^2 * ((∑ i, m₀ i / ρ i) - ∑ i, m i / τ i) := by
  let X (r : ι → ℝ) (i : ι) := (r i)⁻¹ • (u i).val
  have moment (a r : ι → ℝ) (hr : ∀ i, 0 < r i) :
      ∑ i, (a i * r i) * ‖X r i‖^2 = ∑ i, a i / r i := by
    apply Finset.sum_congr rfl
    intro i _
    have hu := mem_sphere_zero_iff_norm.mp (u i).property
    simp only [X,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hr i)),hu,mul_one]
    field_simp [(hr i).ne'] <;> ring
  have dis := path_transport_displacement p row (fun i => m₀ i * ρ i)
    (fun i => m i * τ i) marginal (X ρ) (X τ) mean
  have owner (i : ι) : 0 ≤ m i * τ i := mul_nonneg (hm i) (hτ i).le
  have bound := path_transport_lipschitz_variance p pos row (fun i => m₀ i * ρ i)
    (fun i => m i * τ i) owner marginal (X ρ) (X τ) mean g lip
  rw [moment m₀ ρ hρ,moment m τ hτ] at dis bound
  refine ⟨dis ▸ Finset.sum_nonneg (fun j _ => mul_nonneg (owner j)
    (Finset.sum_nonneg fun i _ => mul_nonneg (pos j i) (sq_nonneg _))), ?_⟩
  have scaled (r : ι → ℝ) (hr : ∀ i, 0 < r i) (i : ι) :
      g (X r i) = g (u i).val / r i := by
    change g ((r i)⁻¹ • (u i).val) = g (u i).val / r i
    rw [hom _ _ (inv_pos.mpr (hr i)),div_eq_inv_mul]
  simp_rw [scaled ρ hρ,scaled τ hτ,values] at bound
  apply le_trans (le_of_eq (Finset.sum_congr rfl ?_)) bound
  intro j _
  field_simp [(hτ j).ne'] <;> ring

/-- The two error terms of the transport estimate have an exact sum. The only
transport input in this identity is conservation of the weighted mass. -/
theorem path_transport_error_identity (m₀ m ρ τ : ι → ℝ)
    (hρ : ∀ i, ρ i ≠ 0) (hτ : ∀ i, τ i ≠ 0)
    (mass : ∑ i, m i * τ i = ∑ i, m₀ i * ρ i) :
    ((∑ i, m₀ i / ρ i) - ∑ i, m i / τ i) + ∑ i, m i * (τ i - 1)^2 / τ i =
      2 * ((∑ i, m₀ i) - ∑ i, m i) + ∑ i, m₀ i * (ρ i - 1)^2 / ρ i := by
  have expand (a x : ι → ℝ) (hx : ∀ i, x i ≠ 0) :
      ∑ i, a i * (x i - 1)^2 / x i =
        (∑ i, a i * x i) - 2 * (∑ i, a i) + ∑ i, a i / x i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hx i] <;> ring
  rw [expand m τ hτ,expand m₀ ρ hρ,mass]
  ring

/-- If the initial radii lie in [1,1+t], the joint error of the transport
estimate costs at most t²/(1+t) times initial mass beyond the change in
ordinary mass. -/
theorem path_transport_joint_error_bound (m₀ m ρ τ : ι → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (hm₀ : ∀ i, 0 ≤ m₀ i)
    (hρ : ∀ i, 1 ≤ ρ i) (hr : ∀ i, ρ i ≤ 1+t) (hτ : ∀ i, 0 < τ i)
    (mass : ∑ i, m i * τ i = ∑ i, m₀ i * ρ i) :
    ((∑ i, m₀ i / ρ i) - ∑ i, m i / τ i) + ∑ i, m i * (τ i - 1)^2 / τ i ≤
      2 * ((∑ i, m₀ i) - ∑ i, m i) + t^2/(1+t) * ∑ i, m₀ i := by
  rw [path_transport_error_identity m₀ m ρ τ
    (fun i => (zero_lt_one.trans_le (hρ i)).ne') (fun i => (hτ i).ne') mass]
  apply add_le_add_right
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have pos : 0 < ρ i := zero_lt_one.trans_le (hρ i)
  have pos' : 0 < 1+t := by linarith
  have radius : (ρ i - 1)^2 / ρ i ≤ t^2 / (1+t) := by
    apply (div_le_div_iff₀ pos pos').mpr
    have hfactor : 0 ≤ (1+t-ρ i) * ((1+t)*ρ i - 1) :=
      mul_nonneg (sub_nonneg.mpr (hr i))
        (sub_nonneg.mpr (by nlinarith [hρ i, mul_nonneg ht pos.le]))
    nlinarith only [hfactor]
  simpa only [mul_div_assoc, mul_comm (t^2/(1+t))] using mul_le_mul_of_nonneg_left radius (hm₀ i)

end AFEquality
