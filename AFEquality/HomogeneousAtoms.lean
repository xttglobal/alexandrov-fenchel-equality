/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MeasureUniqueness
import AFEquality.PolytopeFormula
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Finite atomic normal data, homogeneity and separation by convex support functions. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set NormedSpace
open scoped RealInnerProductSpace
variable {d : ℕ}

/-- Evaluation of a signed finite collection of spherical atoms on a convex support function. -/
def atomTest (P : Body d) : (Sphere d →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun u : Sphere d => h P u.val)

def unitDirection (x : Space d) (hx : x ≠ 0) : Sphere d :=
  ⟨normalize x,mem_sphere_zero_iff_norm.mpr (norm_normalize hx)⟩

/-- A vector represents one atom on its ray with mass equal to its length. -/
def normalAtom (x : Space d) : Sphere d →₀ ℝ :=
  if hx : x = 0 then 0 else Finsupp.single (unitDirection x hx) ‖x‖

@[simp] theorem normalAtom_zero : normalAtom (0 : Space d) = 0 := by simp [normalAtom]

theorem normalAtom_smul (x : Space d) {a : ℝ} (ha : 0 ≤ a) :
    normalAtom (a • x) = a • normalAtom x := by
  classical
  rcases ha.eq_or_lt with rfl | hp
  · simp
  by_cases hx : x = 0
  · simp [hx]
  have hax : a • x ≠ 0 := smul_ne_zero hp.ne' hx
  have ray : unitDirection (a • x) hax = unitDirection x hx :=
    Subtype.ext (normalize_smul_of_pos hp x)
  simp [normalAtom,hx,hax,ray,norm_smul,Real.norm_of_nonneg ha,Finsupp.smul_single]

theorem atomTest_normalAtom (P : Body d) (x : Space d) : atomTest P (normalAtom x) = h P x := by
  classical
  by_cases hx : x = 0
  · subst x
    have hz := h_smul_normal P (0 : Space d) (c:=0) le_rfl
    simpa using hz.symm
  rw [normalAtom,dif_neg hx,atomTest,Finsupp.linearCombination_single,smul_eq_mul]
  exact (h_smul_normal P (normalize x) (norm_nonneg x)).symm.trans (congrArg (h P) (norm_smul_normalize x))

private theorem separates_one (S : Finset (Sphere d)) (u : Sphere d) (hu : u ∉ S) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ v ∈ S, ⟪(v : Space d),u.val⟫ ≤ r := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,zero_lt_one,by simp⟩
  | insert v S hv ih =>
    obtain ⟨r,hr,h₁,hS⟩ := ih (fun h => hu (Finset.mem_insert_of_mem h))
    have nv := mem_sphere_zero_iff_norm.mp v.property
    have nu := mem_sphere_zero_iff_norm.mp u.property
    have ne : (v : Space d) ≠ u.val := fun e => hu ((Subtype.ext e : v = u) ▸ Finset.mem_insert_self _ _)
    have lt : ⟪v.val,u.val⟫ < 1 := lt_of_le_of_ne (real_inner_le_one_of_norm_eq_one nv nu)
      (fun e => ne ((inner_eq_one_iff_of_norm_eq_one nv nu).mp e))
    refine ⟨max r ⟪v.val,u.val⟫,hr.trans (le_max_left ..),max_lt h₁ lt,?_⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact le_max_right .. 
    · exact (hS w hw).trans (le_max_left ..)

/-- Testing against the support functions of compact convex bodies
separates all finite signed atomic measures, including measures of
changing sign. -/
theorem atomTest_ext {a b : Sphere d →₀ ℝ} (eq : ∀ P : Body d, atomTest P a = atomTest P b) : a = b := by
  classical
  let z := a-b
  have hz (P : Body d) : atomTest P z = 0 := by simp [z,eq P]
  suffices z0 : z = 0 by exact sub_eq_zero.mp z0
  ext u
  by_contra h₀
  change z u ≠ 0 at h₀
  have mem := Finsupp.mem_support_iff.mpr h₀
  obtain ⟨r,hr,h₁,hS⟩ := separates_one (z.support.erase u) u (by simp)
  let B : Body d := r • ballBody d
  let H := hullPair B (pointBody u.val)
  have hb (v : Sphere d) : h B v.val = r := by simp [B,h_smul hr]
  have hh (v : Sphere d) : h H v.val = max r ⟪v.val,u.val⟫ := by simp [H,h_hullPair,hb]
  have unit : ⟪u.val,u.val⟫ = 1 := inner_self_eq_one_of_norm_eq_one (mem_sphere_zero_iff_norm.mp u.property)
  have total : (∑ v ∈ z.support, z v * (h H v.val - h B v.val)) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr ((hz H).trans (hz B).symm)
  rw [Finset.sum_eq_single u] at total
  · rw [hh,hb,unit,max_eq_right h₁.le] at total
    exact h₀ ((mul_eq_zero.mp total).resolve_right (sub_ne_zero.mpr h₁.ne'))
  · intro v hv ne
    rw [hh,hb,max_eq_left (hS v (Finset.mem_erase.mpr ⟨ne,hv⟩)),sub_self,mul_zero]
  · exact fun h => (h mem).elim

end AFEquality.SubspaceProduct
