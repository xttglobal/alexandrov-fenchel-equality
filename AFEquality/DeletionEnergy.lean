/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolytopalRigidity
import AFEquality.DeficientSupport

/-! The one-step energy estimate for harmonic extension.
The volume of every projected facet is taken in its own tangent space. -/

noncomputable section
open Set Finset Matrix
open scoped Matrix
namespace AFEquality

/-- The local Alexandrov form on a difference of support functions is
nonpositive when its pairing with a full-dimensional body vanishes.
The reference tuple may be deficient, in which case all its pairings vanish. -/
theorem signed_primitive_facet_nonpos {m : ℕ} (C : Fin m → Body (m+2))
    (P R : Body (m+2)) (full : (interior (R : Set (Space (m+2)))).Nonempty)
    (t : ℝ) (prim : afVolume P R C = t*afVolume R R C) :
    afVolume P P C - 2*t*afVolume P R C + t^2*afVolume R R C ≤ 0 := by
  by_cases hc : EssentialCollection C
  · have h1 := (essentialCollection_cons_full_iff (show m+1 ≤ m+2 by omega) R full C).mpr hc
    have h2 := (essentialCollection_cons_full_iff (le_refl _) R full (Fin.cons R C)).mpr h1
    have pos : 0 < afVolume R R C := (mixedVolume_pos_iff_essentialCollection _).mpr h2
    have lower := alexandrov_fenchel m P R C
    rw [prim] at lower ⊢
    apply nonpos_of_mul_nonpos_left (b := afVolume R R C) _ pos
    nlinarith only [lower]
  · have vanish (S T : Body (m+2)) : afVolume S T C = 0 := by
      apply le_antisymm ?_ (afVolume_nonneg_of_measure (mixedAreaMeasure_represents _) _)
      apply le_of_not_gt
      intro hp
      exact hc (essentialCollection_tail T C (essentialCollection_tail S (Fin.cons T C)
        (essentialCollection_of_mixedVolume_pos _ hp)))
    rw [vanish P P,vanish P R,vanish R R]
    simp

namespace FacetMatrix.SimpleFacetChart

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On the simple chart, write the extended function as `h_P−t h_R`.
Replacing a body by a smaller one decreases the negative Alexandrov
quadratic form whenever the extended values are harmonic on the affected
rays. All other reference bodies may be flat. -/
theorem harmonic_deletion_energy (A : SimpleFacetChart (m+3) ι) (basis : A.Basis)
    (D : Fin m → Body (m+3)) (polyD : ∀ j, IsPolytope (D j))
    (refD : ∀ j, faceRefines A.body (D j)) (P : Body (m+3)) (polyP : IsPolytope P)
    (refP : faceRefines A.body P) (t : ℝ) (X Z : Body (m+3))
    (sub : (Z : Set (Space (m+3))) ⊆ (X : Set (Space (m+3))))
    (harmonic : ∀ i, A.heights Z i < A.heights X i →
      (A.mixedMatrix basis A.body D *ᵥ (A.heights P - t • A.heights A.body)) i = 0) :
    let quadratic (T : Body (m+3)) := afVolume P P (Fin.cons T D) -
      2*t*afVolume A.body P (Fin.cons T D) + t^2*afVolume A.body A.body (Fin.cons T D)
    quadratic X ≤ quadratic Z := by
  let R := A.body
  let d := (m+3 : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  let V (i : ι) (S T : Body (m+3)) := afVolume (projectedFace S (A.normal i))
    (projectedFace T (A.normal i)) (fun j => projectedFace (D j) (A.normal i))
  let localQ (i : ι) := V i P P - 2*t*V i P R + t^2*V i R R
  have form (T S H : Body (m+3)) (polyS : IsPolytope S) (polyH : IsPolytope H)
      (refS : faceRefines R S) (refH : faceRefines R H) :
      afVolume H S (Fin.cons T D) = ∑ i, A.heights T i * (V i S H/d) := by
    rw [swap_first_third]
    exact (mixed_pairing_from_rows R H D A.normal (A.heights R) A.present A.centered
      A.injective (fun x hx => (A.simple x hx).1) polyH polyD refH refD T S polyS refS).symm
  have expand (T : Body (m+3)) :
      afVolume P P (Fin.cons T D) - 2*t*afVolume R P (Fin.cons T D) +
        t^2*afVolume R R (Fin.cons T D) = ∑ i, A.heights T i * (localQ i/d) := by
    rw [form T P P polyP polyP refP refP,form T P R polyP A.poly refP (.refl _),
      form T R R A.poly A.poly (.refl _) (.refl _)]
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [localQ]
    ring
  change _ - _ + _ ≤ _ - _ + _
  rw [expand X,expand Z]
  apply Finset.sum_le_sum
  intro i _
  have comp : A.heights Z i ≤ A.heights X i :=
    (support_le Z _).mpr fun y hy => le_support X _ (sub hy)
  rcases comp.eq_or_lt with equal | strict
  · rw [equal]
  apply mul_le_mul_of_nonpos_right comp
  apply div_nonpos_of_nonpos_of_nonneg _ hd.le
  have row := harmonic i strict
  simp only [Matrix.mulVec_sub,Matrix.mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at row
  rw [A.mixedMatrix_heights basis A.body D P refP i,
    A.mixedMatrix_heights basis A.body D A.body (.refl _) i] at row
  change V i P R/d - t*(V i R R/d) = 0 at row
  have prim : V i P R = t*V i R R := by
    field_simp [hd.ne'] at row
    linarith
  have full := projectedFace_interior_of_simple R A.normal (A.heights R) A.present
    (fun x hx => (A.simple x hx).2) i rfl
  exact signed_primitive_facet_nonpos _ _ _ full t prim

end FacetMatrix.SimpleFacetChart
end AFEquality
