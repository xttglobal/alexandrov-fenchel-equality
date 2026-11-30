/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.TightPresentation
import AFEquality.SupportLinear

noncomputable section
namespace AFEquality.FacetMatrix
open Set
open scoped RealInnerProductSpace Pointwise

/-- A centered simple common normal fan, in its irredundant facet coordinates. -/
structure SimpleFacetChart (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  body : Body n
  poly : IsPolytope body
  centered : (0 : Space n) ∈ interior (body : Set _)
  normal : ι → Sphere n
  injective : Function.Injective normal
  present : (body : Set _) = supportRegion (fun i => (normal i).val) (fun i => h body (normal i).val)
  simple : ∀ x ∈ (body : Set (Space n)).extremePoints ℝ,
    Function.Bijective (fun y : Space n => fun i : activeSet (fun j => (normal j).val)
      (fun j => h body (normal j).val) x => ⟪(normal i).val,y⟫)

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem SimpleFacetChart.height_pos (A : SimpleFacetChart n ι) (i : ι) : 0 < h A.body (A.normal i).val := by
  apply support_pos_of_zero_mem_interior A.centered
  intro hv
  simpa [hv] using mem_sphere_zero_iff_norm.mp (A.normal i).property

/-- Every centered full-dimensional polytope has a common simple chart with
distinct facet normals. -/
theorem exists_simple_facet_chart (K : Body (n+1)) (poly : IsPolytope K)
    (centered : (0 : Space (n+1)) ∈ interior (K : Set _)) :
    ∃ (ι : Type) (ft : Fintype ι) (de : DecidableEq ι) (_ : Nonempty ι)
      (A : @SimpleFacetChart (n+1) ι ft de), faceRefines A.body K := by
  classical
  obtain ⟨u,b,R,he,hp,h0,hs,ref⟩ := exists_simple_refinement K poly centered
  let T := {i // h R (u i).val = b i}
  let un := fun i : T => u i
  have hb (i) : 0 < b i := lt_of_lt_of_le (support_pos_of_zero_mem_interior h0
    (fun hr => by simpa [hr] using mem_sphere_zero_iff_norm.mp (u i).property))
    ((support_le R _).mpr fun x hx => (he ▸ hx : x ∈ supportRegion (fun i => (u i).val) b) i)
  have tight := supportRegion_tight R _ b hb he
  obtain ⟨inj,simple⟩ := tight_presentation_simple R (fun i => (u i).val) b he hs
  have bh : (fun i : T => b i.val) = fun i => h R (un i).val := funext fun i => i.property.symm
  rw [bh] at tight simple
  have nonempty : Nonempty T := by
    by_contra hn
    letI : IsEmpty T := not_nonempty_iff.mp hn
    obtain ⟨x,hx⟩ := R.isCompact.extremePoints_nonempty R.nonempty
    obtain ⟨z,w,ne⟩ := exists_pair_ne (Space (n+1))
    apply ne
    apply (simple x hx).1
    exact funext fun j => isEmptyElim j.val
  exact ⟨T,inferInstance,inferInstance,nonempty,
    ⟨R,hp,h0,un,fun _ _ eq => inj (congrArg Subtype.val eq),tight,simple⟩,ref⟩

/-- Realization of a signed perturbation along any coarser body containing
a positive copy of the chart body as a Minkowski summand. -/
theorem SimpleFacetChart.signed_pencil (A : SimpleFacetChart n ι) (H : Body n)
    (B : Body n) (polyB : IsPolytope B) (refB : faceRefines A.body B)
    {t : ℝ} (ht : 0 < t) (hH : H = B+t • A.body) (v : ι → ℝ) :
    ∃ (P : Body n) (c : ℝ), IsPolytope P ∧ faceRefines A.body P ∧ 0 < c ∧
      ∀ i, h P (A.normal i).val - c*h H (A.normal i).val = v i := by
  obtain ⟨Q,a,ha,hQ,ref,_,coord⟩ :=
    signed_support_realization A.body (fun j => (A.normal j).val) (fun j => h A.body (A.normal j).val)
      A.height_pos A.present A.poly A.simple v
  let c := a/t
  have hc : 0 < c := div_pos ha ht
  have ct : c*t = a := div_mul_cancel₀ a ht.ne'
  refine ⟨Q+c • B,c,hQ.add (polyB.smul c),ref.add (refB.smul hc.le),hc,?_⟩
  intro i
  rw [hH,h_add,h_add,h_smul hc.le,h_smul ht.le,coord i rfl]
  nlinarith only [congrArg (fun r => r*h A.body (A.normal i).val) ct]

end AFEquality.FacetMatrix
