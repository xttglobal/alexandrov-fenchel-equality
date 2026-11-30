/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FixedCoarseGap
import AFEquality.ChartDeletionPath
import AFEquality.CoarseTransport

/-! The fixed-frame estimate and motion of the deletion path give the
coarse inequality for the original Lipschitz test at its initial rays. -/

noncomputable section
namespace AFEquality.FacetMatrix.SimpleFacetChart
open Set Finset MeasureTheory Matrix
open scoped Matrix NNReal
variable {m : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem integral_pathMass (A : SimpleFacetChart (m+3) ι) (b : A.Basis) (C : Fin (m+1) → Body (m+3))
    (pC : ∀ i, IsPolytope (C i)) (rC : ∀ i, faceRefines A.body (C i)) (f : C(Sphere (m+3),ℝ)) :
    (∫ u, f u ∂(mixedAreaMeasure (Fin.cons A.body C)).toMeasure) / (m+3:ℝ) =
      ∑ i, f (A.normal i)*A.pathMass C i := by
  rw [←Fin.cons_self_tail C]
  rw [A.pathMass_cons b]
  exact A.integral_chart_mass b _ _ _ (pC _) (fun j => pC j.succ) A.poly (rC _)
    (fun j => rC j.succ) (.refl _) f

theorem pathMass_nonneg (A : SimpleFacetChart (m+3) ι) (C : Fin (m+1) → Body (m+3)) (i : ι) :
    0 ≤ A.pathMass C i := div_nonneg (mixedVolume_nonneg_of_area (mixedAreaMeasure_represents _) _) (by positivity)

theorem normal_mem_ball_support_of_mass_pos (A : SimpleFacetChart (m+3) ι) (b : A.Basis)
    (C : Fin (m+1) → Body (m+3)) (pC : ∀ i, IsPolytope (C i)) {i : ι} (pos : 0 < A.pathMass C i) :
    A.normal i ∈ (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support := by
  apply area_support_subset_ball (fun T => (mixedAreaMeasure (Fin.cons T C)).toMeasure)
    (fun T => mixedAreaMeasure_represents _) A.body
  obtain ⟨μ,rep,s⟩ := polytopal_area_support (Fin.cons A.body C) (Fin.cases A.poly pC)
  rw [(mixedAreaMeasure_represents _).unique rep,s]
  rw [← Fin.cons_self_tail C,A.pathMass_cons b,A.mixedMatrix_heights b _ _ _ (.refl _) i] at pos
  rw [← Fin.cons_self_tail C]
  change 0 < mixedVolume _
  rw [facePair_eq_weight]
  exact (div_pos_iff_of_pos_right (by positivity : 0 < (m+3:ℝ))).mp pos

/-- The path estimate on a fixed coarse tuple, with its radical represented
in a chosen trace space. Every fine-frame measure sees exactly those kernel
values on its positive rays. The constant is uniform in the choice of fine
frame. -/
theorem fixed_trace_gap (S : SimpleFacetChart (m+3) κ) (bs : S.Basis)
    (Q : Fin (m+1) → Body (m+3)) (pQ : ∀ i, IsPolytope (Q i)) (rQ : ∀ i, faceRefines S.body (Q i))
    (ess : EssentialCollection Q) (shell : ∀ u : Sphere (m+3), 1 ≤ h S.body u.val ∧ h S.body u.val ≤ 2)
    (V : Submodule ℝ C(Sphere (m+3),ℝ))
    (trace : ∀ P T : Body (m+3), IsPolytope P → IsPolytope T →
      (mixedAreaMeasure (Fin.cons P Q)).toMeasure = (mixedAreaMeasure (Fin.cons T Q)).toMeasure →
      ∃ g : V, EqOn (sphereSupport P-sphereSupport T) g.val (mixedAreaMeasure (Fin.cons (ballBody _) Q)).toMeasure.support) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : SimpleFacetChart (m+3) ι)
      (b : A.Basis), faceRefines A.body S.body →
      (∀ u : Sphere (m+3), 1 ≤ h A.body u.val ∧ h A.body u.val ≤ 2) →
      ∀ y : ι → ℝ, y ⬝ᵥ A.pathMass Q = 0 → ∃ g : V,
      ∑ i, A.pathMass Q i*(y i-g.val (A.normal i))^2 ≤ c*(-(y ⬝ᵥ (A.pathMatrix b Q *ᵥ y))) := by
  rw [← Fin.cons_self_tail Q] at ess
  obtain ⟨c,cp,gap⟩ := S.fixed_coarse_weak_inequality bs (Q 0) (Fin.tail Q) (pQ _) (fun j => pQ j.succ)
    (rQ _) (fun j => rQ j.succ) ess shell
  refine ⟨c,cp,?_⟩
  intro ι ft de A b ref bounds y orth
  rw [← Fin.cons_self_tail Q,A.pathMass_cons b] at orth
  obtain ⟨P,T,pP,pT,_,_,null,bound⟩ := gap ι A b ref bounds y orth
  unfold quadraticArea at null
  rw [Fin.cons_self_tail] at null
  obtain ⟨g,agrees⟩ := trace _ _ pP pT null
  refine ⟨g,?_⟩
  have eq : (∑ i, A.pathMass Q i*(y i-g.val (A.normal i))^2) =
      ∑ i, (y i-(A.heights P-A.heights T) i)^2*A.pathMass Q i := by
    apply sum_congr rfl
    intro i _
    by_cases z : A.pathMass Q i = 0
    · simp [z]
    have val := agrees (A.normal_mem_ball_support_of_mass_pos b Q pQ (lt_of_le_of_ne (A.pathMass_nonneg Q i) (Ne.symm z)))
    rw [←val,mul_comm]
    rfl
  rw [eq,← Fin.cons_self_tail Q,A.pathMass_cons b,A.pathMatrix_cons]
  exact bound

/-- The finite coarse inequality, using the constant radius vector
for the barycentric estimate. All masses are divided by ambient dimension. -/
theorem deletion_path_trace_estimate (A : SimpleFacetChart (m+3) ι) (b : A.Basis)
    (P Q : Fin (m+1) → Body (m+3)) (path : Relation.ReflTransGen A.IsVertexDeletion P Q)
    (V : Submodule ℝ C(Sphere (m+3),ℝ)) (c c₀ : ℝ) (hc : 0 ≤ c) (hp : 0 < c₀)
    (gap : ∀ y : ι → ℝ, y ⬝ᵥ A.pathMass Q = 0 → ∃ g : V,
      ∑ i, A.pathMass Q i*(y i-g.val (A.normal i))^2 ≤ c*(-(y ⬝ᵥ (A.pathMatrix b Q *ᵥ y))))
    (lower : ∀ g : V, c₀*‖g.val‖^2 ≤ ∑ i, A.pathMass Q i*(g.val (A.normal i))^2)
    (f : Space (m+3) → ℝ) (L : ℝ≥0) (lip : LipschitzWith L f)
    (hom : ∀ (a : ℝ) (x : Space (m+3)), 0 < a → f (a • x) = a*f x)
    (orth : (fun i => f (A.normal i).val) ⬝ᵥ A.pathMass P = 0) :
    let z := fun i => f (A.normal i).val
    let ε := 2*((∑ i, A.pathMass P i)-∑ i, A.pathMass Q i)
    ε ≤ c₀/8 → ∃ g : V, ∑ i, A.pathMass Q i*(z i-g.val (A.normal i))^2 ≤
      4*c*(-(z ⬝ᵥ (A.pathMatrix b P *ᵥ z))) + (20+8*(∑ i, A.pathMass Q i)/c₀)*(L:ℝ)^2*ε := by
  intro z ε small
  obtain ⟨E,pos,preserve,action,radius,motion⟩ := A.vertex_deletion_path_transport b path 1 (fun _ => zero_lt_one)
  let τ := E *ᵥ (1 : ι → ℝ)
  have q := action z
  obtain ⟨g,bound⟩ := gap (E *ᵥ z) ((preserve z).trans orth)
  have rad := radius 0 le_rfl (fun _ => le_rfl) (fun _ => by simp)
  have mov := motion f L lip hom
  let Θ := (∑ i, A.pathMass P i) - ∑ i, A.pathMass Q i/τ i
  have theta : 0 ≤ Θ := by simpa only [Pi.one_apply,div_one] using mov.1
  have joint : Θ+(∑ i, A.pathMass Q i*((τ i-1)^2/τ i)) ≤ ε := by
    simpa only [Θ,ε,τ,Pi.one_apply,div_one,zero_pow (by decide : 2 ≠ 0),zero_div,zero_mul,add_zero,mul_div_assoc] using rad
  have radial := sum_nonneg (s := Finset.univ) (fun i _ =>
    mul_nonneg (A.pathMass_nonneg Q i) (div_nonneg (sq_nonneg (τ i-1)) (pos i).le))
  have motion' : ∑ i, A.pathMass Q i*(((E *ᵥ z) i-z i)^2/τ i) ≤ (L:ℝ)^2*ε := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (show Θ ≤ ε by linarith only [joint,radial]) (sq_nonneg _))
    simpa only [Θ,τ,z,Pi.one_apply,div_one,mul_div_assoc] using mov.2
  have zero : f 0 = 0 := by
    have h := hom 2 0 (by positivity)
    rw [smul_zero] at h
    linarith only [h]
  have test i : (z i)^2 ≤ (L:ℝ)^2 := by
    have h := lip.dist_le_mul (A.normal i).val 0
    rw [zero,dist_zero_right,dist_zero_right,mem_sphere_zero_iff_norm.mp (A.normal i).property,mul_one] at h
    simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) h 2
  have sup i : (g.val (A.normal i))^2 ≤ ‖g.val‖^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (g.val.norm_coe_le_norm (A.normal i)) 2
  have bound' := bound.trans (mul_le_mul_of_nonneg_left (neg_le_neg q) hc)
  refine ⟨g,?_⟩
  simpa only [mul_assoc,Function.comp_apply] using coarse_transport_estimate (A.pathMass Q) τ z (E *ᵥ z) (g.val ∘ A.normal)
    L ‖g.val‖ c₀ ε _ (A.pathMass_nonneg Q) pos test sup hp small (by linarith only [joint,theta])
    motion' (lower g) bound'

end AFEquality.FacetMatrix.SimpleFacetChart
