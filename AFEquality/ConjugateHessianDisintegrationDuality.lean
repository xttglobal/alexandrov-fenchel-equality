/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ConjugateHessianDisintegration

/-! Planar subgradient-graph duality with positive quadratic perturbations. -/

noncomputable section
namespace AFEquality.ConjugateHessianDisintegration
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

/-- The quadratic potential of a symmetric linear map. -/
def quad (A : Space 2 →ₗ[ℝ] Space 2) (x : Space 2) : ℝ := ⟪A x,x⟫ / 2

private theorem quad_line {A : Space 2 →ₗ[ℝ] Space 2}
    (sym : ∀ x y, ⟪A x,y⟫ = ⟪A y,x⟫) (x d : Space 2) (t : ℝ) :
    quad A (x+t • d) = quad A x + t*⟪A x,d⟫ + t^2*quad A d := by
  simp only [quad,map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,sym d x]
  ring

/-- Adding a positive quadratic translates every slope at a point, even on the boundary. -/
theorem subgrad_add_quad {K : Set (Space 2)} {f : Space 2 → ℝ} (hf : ConvexOn ℝ K f)
    {A : Space 2 →ₗ[ℝ] Space 2} (sym : ∀ x y, ⟪A x,y⟫ = ⟪A y,x⟫)
    (pos : ∀ d, 0 ≤ ⟪A d,d⟫) {x : Space 2} (hx : x ∈ K) (p : Space 2) :
    innerSL ℝ p ∈ subgradOn K (fun z => f z+quad A z) x ↔
      innerSL ℝ (p-A x) ∈ subgradOn K f x := by
  constructor
  · intro h y hy
    let d := y-x
    have alc (t : ℝ) : (1-t) • x+t • y = x+t • d := by
      dsimp [d]; rw [sub_smul,one_smul,smul_sub]; abel
    have upper : ∀ᶠ t : ℝ in 𝓝[>] 0,
        ⟪p-A x,d⟫ ≤ f y-f x+t*quad A d := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),
        (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
        with t ht ht'
      have ht₀ : 0 < t := ht
      have hsum : 1-t+t=1 := by ring
      have hmem := hf.1 hx hy (sub_nonneg.mpr ht'.le) ht₀.le hsum
      have hconv := hf.2 hx hy (sub_nonneg.mpr ht'.le) ht₀.le hsum
      rw [alc] at hmem hconv
      have hs := h _ hmem
      change f x + quad A x + (innerSL ℝ p) (x+t • d-x) ≤ f (x+t • d)+quad A (x+t • d) at hs
      rw [add_sub_cancel_left,innerSL_apply_apply,real_inner_smul_right,quad_line sym] at hs
      simp only [smul_eq_mul] at hconv
      apply (mul_le_mul_iff_of_pos_left ht₀).mp
      rw [inner_sub_left]
      linarith only [hs,hconv]
    have tend : Tendsto (fun t : ℝ => f y-f x+t*quad A d) (𝓝[>] 0) (𝓝 (f y-f x)) := by
      have ct : Continuous (fun t : ℝ => f y-f x+t*quad A d) := by fun_prop
      simpa only [zero_mul,add_zero] using
        (ct.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    have lim := le_of_tendsto_of_tendsto tendsto_const_nhds tend upper
    change f x + ⟪p-A x,d⟫ ≤ f y
    linarith
  · intro h y hy
    have hs := h y hy
    have line := quad_line sym x (y-x) 1
    simp only [one_smul,one_mul,one_pow] at line
    rw [show x+(y-x)=y by abel] at line
    have hpos : 0 ≤ quad A (y-x) := div_nonneg (pos _) (by norm_num)
    change f x + ⟪p-A x,y-x⟫ ≤ f y at hs
    rw [inner_sub_left] at hs
    change f x+quad A x+⟪p,y-x⟫ ≤ f y+quad A y
    linarith

/-- The perturbed primal slope set is the linear image of the perturbed dual slope set. -/
theorem perturbed_slope_image {K : Set (Space 2)} (S : Slice K) (D : Set (Space 2)) (inc : D ⊆ K)
    (A : Space 2 ≃ₗ[ℝ] Space 2) (sym : ∀ x y, ⟪A x,y⟫ = ⟪A y,x⟫)
    (pos : ∀ x, 0 ≤ ⟪A x,x⟫) :
    {z | innerSL ℝ z ∈ subgradientImage K D (fun x => S.f x+quad A.toLinearMap x)} =
      A '' {z | innerSL ℝ z ∈ subgradientImage univ (S.point ⁻¹' D)
        (fun p => S.conjugate p+quad A.symm.toLinearMap p)} := by
  have sym' (x y : Space 2) : ⟪A.symm x,y⟫ = ⟪A.symm y,x⟫ := by
    simpa only [A.apply_symm_apply,real_inner_comm (A.symm x),real_inner_comm (A.symm y)] using
      (sym (A.symm y) (A.symm x))
  have pos' (x : Space 2) : 0 ≤ ⟪A.symm x,x⟫ := by
    simpa only [A.apply_symm_apply,real_inner_comm (A.symm x)] using pos (A.symm x)
  have pri (x p : Space 2) (hx : x ∈ D) :=
    (subgrad_add_quad S.strict.convexOn (A := A.toLinearMap) sym pos (inc hx) p).trans (S.point_eq_iff (inc hx)).symm
  have dual (p z : Space 2) :=
    (subgrad_add_quad S.convex_conjugate (A := A.symm.toLinearMap) sym' pos' (mem_univ p) z).trans S.subgrad_conjugate
  ext z
  constructor
  · rintro ⟨x,hx,h⟩
    let p := z-A x
    have lab : S.point p = x := (pri _ _ hx).mp h
    refine ⟨A.symm z,⟨p,show S.point p ∈ D by rwa [lab],(dual _ _).mpr ?_⟩,A.apply_symm_apply _⟩
    rw [lab]
    simp [p]
  · rintro ⟨b,⟨p,hp,hb⟩,rfl⟩
    have he := (dual _ _).mp hb
    refine ⟨S.point p,hp,(pri _ _ hp).mpr ?_⟩
    change b-A.symm p=S.point p at he
    have key : A b-A (S.point p)=p := by rw [← he,map_sub,A.apply_symm_apply]; abel
    exact congrArg S.point key

/-- Alexandrov masses under the exact subgradient graph exchange, with its Jacobian. -/
theorem perturbed_mongeAmpereMass {K : Set (Space 2)} (S : Slice K) (D : Set (Space 2)) (inc : D ⊆ K)
    (A : Space 2 ≃ₗ[ℝ] Space 2) (sym : ∀ x y, ⟪A x,y⟫ = ⟪A y,x⟫)
    (pos : ∀ x, 0 ≤ ⟪A x,x⟫) :
    mongeAmpereMass K D (fun x => S.f x+quad A.toLinearMap x) =
      |LinearMap.det A.toLinearMap| * mongeAmpereMass univ (S.point ⁻¹' D)
        (fun p => S.conjugate p+quad A.symm.toLinearMap p) := by
  unfold mongeAmpereMass Measure.real
  rw [perturbed_slope_image S D inc A sym pos]
  rw [show (⇑A : Space 2 → Space 2) = ⇑A.toLinearMap by rfl,Measure.addHaar_image_linearMap,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]

end AFEquality.ConjugateHessianDisintegration
