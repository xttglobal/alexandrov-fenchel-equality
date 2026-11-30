/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.UpperSupportBodies
import AFEquality.HomogeneousAtoms
import Mathlib.Analysis.Convex.Intrinsic

/-! The area measure of a Wulff body is carried by its active defining constraints. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology
variable {n m : ℕ}

def wulffSet (g : C(Sphere n,ℝ)) : Set (Space n) := {x | ∀ u : Sphere n, ⟪u.val,x⟫ ≤ g u}

private theorem wulffSet_eq_inter (g : C(Sphere n,ℝ)) :
    wulffSet g = ⋂ u : Sphere n, {x | (innerSL ℝ u.val) x ≤ g u} := by
  ext x; simp [wulffSet,innerSL_apply_apply]

theorem wulffSet_convex (g : C(Sphere n,ℝ)) : Convex ℝ (wulffSet g) := by
  rw [wulffSet_eq_inter]
  exact convex_iInter (fun u => convex_halfSpace_le (innerSL ℝ u.val).toLinearMap.isLinear _)

private theorem unit_pairing (u : Sphere n) : ⟪u.val,u.val⟫ = 1 :=
  inner_self_eq_one_of_norm_eq_one (mem_sphere_zero_iff_norm.mp u.property)

theorem wulffSet_compact (g : C(Sphere n,ℝ)) : IsCompact (wulffSet g) := by
  have closed : IsClosed (wulffSet g) := by
    rw [wulffSet_eq_inter]
    exact isClosed_iInter fun u => isClosed_le (innerSL ℝ u.val).continuous continuous_const
  apply (isCompact_closedBall (0 : Space n) ‖g‖).of_isClosed_subset closed
  intro x hx
  rw [mem_closedBall_zero_iff]
  by_cases nz : x = 0
  · simp [nz]
  let u := SubspaceProduct.unitDirection x nz
  have ev := hx u
  have inner : ⟪u.val,x⟫ = ‖x‖ := by
    change ⟪‖x‖⁻¹ • x,x⟫ = _
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr nz]
  exact (inner ▸ ev).trans ((le_abs_self (g u)).trans (g.norm_coe_le_norm u))

def wulffBody (g : C(Sphere n,ℝ)) (hn : ∀ u, 0 ≤ g u) : Body n :=
  ⟨wulffSet g,wulffSet_convex g,wulffSet_compact g,⟨0,fun u => by simpa using hn u⟩⟩

theorem wulff_support_le (g : C(Sphere n,ℝ)) (hn : ∀ u, 0 ≤ g u) (u : Sphere n) :
    h (wulffBody g hn) u.val ≤ g u := (support_le _ _).mpr fun _ h => h u

private theorem active_at_support (g : C(Sphere n,ℝ)) (hn : ∀ u, 0 ≤ g u)
    (w : Sphere n) {x : Space n} (hx : x ∈ exposedFace (wulffBody g hn) w.val) :
    ∃ u : Sphere n, ⟪u.val,x⟫ = g u := by
  classical
  let margin := fun u : Sphere n => g u - ⟪u.val,x⟫
  have cv : Continuous margin := g.continuous.sub (continuous_subtype_val.inner continuous_const)
  obtain ⟨u,_,min⟩ := isCompact_univ.exists_isMinOn ⟨w,mem_univ _⟩ cv.continuousOn
  have nonneg : 0 ≤ margin u := sub_nonneg.mpr (hx.1 u)
  rcases nonneg.eq_or_lt with eq | pos
  · exact ⟨u,(sub_eq_zero.mp eq.symm).symm⟩
  have inK : x + margin u • w.val ∈ wulffBody g hn := by
    intro v
    have hmin : margin u ≤ g v - ⟪v.val,x⟫ := min (mem_univ v)
    have hdot := real_inner_le_one_of_norm_eq_one (mem_sphere_zero_iff_norm.mp v.property)
      (mem_sphere_zero_iff_norm.mp w.property)
    rw [inner_add_right,real_inner_smul_right]
    linarith only [hmin,mul_le_mul_of_nonneg_left hdot pos.le]
  have worse : ⟪w.val,x+margin u • w.val⟫ ≤ h (wulffBody g hn) w.val :=
    le_support _ (innerSL ℝ w.val) inK
  rw [inner_add_right,real_inner_smul_right,unit_pairing,mul_one,hx.2] at worse
  linarith

private theorem normal_at_relint_face (K : Body n) (w u : Sphere n) {x : Space n}
    (hx : x ∈ intrinsicInterior ℝ (exposedFace K w.val)) (hu : x ∈ exposedFace K u.val) :
    u.val ∈ faceNormalCone K w.val := by
  let F := exposedFace K w.val
  have hxF : x ∈ F := intrinsicInterior_subset hx
  obtain ⟨xx,hxx,hex⟩ := hx
  intro y hy
  refine ⟨hy.1,?_⟩
  let R := affineSpan ℝ F
  let path (t : ℝ) : R := ⟨t • (x-y)+x,R.smul_vsub_vadd_mem t
    (subset_affineSpan ℝ F hxF) (subset_affineSpan ℝ F hy) (subset_affineSpan ℝ F hxF)⟩
  have p₀ : path 0 = xx := Subtype.ext (by simp [path,hex])
  have cp : Continuous path := by apply Continuous.subtype_mk; fun_prop
  have near : ∀ᶠ t : ℝ in 𝓝 0, (path t).val ∈ F :=
    (cp.tendsto 0) (p₀.symm ▸ mem_interior_iff_mem_nhds.mp hxx)
  obtain ⟨t,ht,hz⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (near.filter_mono nhdsWithin_le_nhds)).exists
  have bound : ⟪u.val,t • (x-y)+x⟫ ≤ h K u.val := le_support K (innerSL ℝ u.val) hz.1
  rw [inner_add_right,real_inner_smul_right,inner_sub_right,hu.2] at bound
  apply le_antisymm (le_support K (innerSL ℝ u.val) hy.1)
  by_contra! h
  change ⟪u.val,y⟫ < AFEquality.h K u.val at h
  nlinarith only [bound,mul_pos ht (sub_pos.mpr h)]

/-- Except for a set of diagonal area measure zero, the support function agrees with the
continuous prescribed height in the defining halfspace intersection. -/
theorem wulff_contact_ae (g : C(Sphere (m+2),ℝ)) (hp : ∀ u, 0 < g u) :
    ∀ᵐ u ∂(mixedAreaMeasure (fun _ : Fin (m+1) => wulffBody g (fun u => (hp u).le)) : Measure (Sphere (m+2))),
      sphereSupport (wulffBody g (fun u => (hp u).le)) u = g u := by
  classical
  let K := wulffBody g (fun u => (hp u).le)
  obtain ⟨A,_,large,null⟩ := mixedArea_large_normal_cone_null K K m le_rfl
  have hn : (mixedAreaMeasure (fun _ : Fin (m+1) => K) : Measure _) A = 0 := by
    simpa using null Finset.univ (by simp)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with w hout
  by_contra miss
  obtain ⟨x,hx⟩ := (exposedFace_nonempty K w.val).intrinsicInterior ((isExposed_exposedFace K w.val).convex K.convex)
  have xf : x ∈ exposedFace K w.val := intrinsicInterior_subset hx
  obtain ⟨u,hu⟩ := active_at_support g _ w xf
  have contact : h K u.val = g u := le_antisymm (wulff_support_le g _ u)
    (hu ▸ le_support K (innerSL ℝ u.val) xf.1)
  have un : u.val ∈ faceNormalCone K w.val := normal_at_relint_face K w u hx ⟨xf.1,hu.trans contact.symm⟩
  have wn : w.val ∈ faceNormalCone K w.val := fun _ h => h
  have no : w.val ≠ 0 := by intro z; have := unit_pairing w; simp [z] at this
  have independent : LinearIndependent ℝ ![w.val,u.val] := by
    apply (LinearIndependent.pair_iff' no).mpr
    intro a eq
    have norm := congrArg norm eq
    rw [norm_smul,Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp w.property,
      mem_sphere_zero_iff_norm.mp u.property,mul_one,abs_eq (by norm_num : 0 ≤ (1:ℝ))] at norm
    rcases norm with rfl | rfl
    · rw [one_smul] at eq
      exact miss ((Subtype.ext eq : w = u) ▸ contact)
    · rw [neg_one_smul] at eq
      rw [← eq,inner_neg_left,xf.2] at hu
      have z : 0 ≤ h K w.val := by
        have zero : (0 : Space (m+2)) ∈ K := fun v => by simpa using (hp v).le
        simpa [h] using (le_support K (innerSL ℝ w.val) zero)
      linarith only [z,hu,hp u]
  apply hout
  apply large
  have inc : Submodule.span ℝ (range ![w.val,u.val]) ≤ Submodule.span ℝ (faceNormalCone K w.val) := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact wn
    · exact un
  have rank := Submodule.finrank_mono inc
  rw [finrank_span_eq_card independent,Fintype.card_fin] at rank
  change m+2-m ≤ _
  omega

end AFEquality
