/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SignedInequality
import AFEquality.PolytopalRigidity
import AFEquality.FacetPicone

/-! The mass-orthogonal hyperplane of the facet matrix of a vertex deletion. -/

noncomputable section
open Set Finset Matrix
open scoped Matrix RealInnerProductSpace
namespace AFEquality.FacetMatrix.SimpleFacetChart

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mixedMatrix_heights_pair (A : SimpleFacetChart (m+3) ι) (basis : A.Basis)
    (H : Body (m+3)) (D : Fin m → Body (m+3)) (hH : IsPolytope H)
    (hD : ∀ i, IsPolytope (D i)) (rH : faceRefines A.body H)
    (rD : ∀ i, faceRefines A.body (D i)) (S T : Body (m+3)) (pT : IsPolytope T)
    (rT : faceRefines A.body T) :
    A.heights S ⬝ᵥ (A.mixedMatrix basis H D *ᵥ A.heights T) = afVolume S T (Fin.cons H D) := by
  change ∑ i, h S (A.normal i).val * (A.mixedMatrix basis H D *ᵥ A.heights T) i = _
  simp_rw [A.mixedMatrix_heights basis H D T rT]
  exact mixed_pairing_from_rows A.body H D A.normal (A.heights A.body) A.present A.centered
    A.injective (fun x hx => (A.simple x hx).1) hH hD rH rD S T pT rT

theorem mixedMatrix_symmetric (A : SimpleFacetChart (m+3) ι) (basis : A.Basis)
    (H : Body (m+3)) (D : Fin m → Body (m+3)) (hH : IsPolytope H)
    (hD : ∀ i, IsPolytope (D i)) (rH : faceRefines A.body H)
    (rD : ∀ i, faceRefines A.body (D i)) : (A.mixedMatrix basis H D).IsSymm := by
  let V := {T : Body (m+3) // IsPolytope T ∧ faceRefines A.body T}
  let height (P : V) := A.heights P.val
  let R : V := ⟨A.body,A.poly,faceRefines.refl _⟩
  apply isSymm_of_signed_support _ height R
  · intro v
    obtain ⟨P,t,_,pP,rP,_,coord⟩ := signed_support_realization A.body
      (fun j => (A.normal j).val) (A.heights A.body) A.height_pos A.present A.poly A.simple v
    refine ⟨⟨P,pP,rP⟩,t,funext fun i => ?_⟩
    change v i = h P (A.normal i).val - t * A.heights A.body i
    rw [coord i rfl]
    ring
  · intro P Q
    exact (A.mixedMatrix_heights_pair basis H D hH hD rH rD P.val Q.val Q.property.1 Q.property.2).trans
      ((afVolume_comm P.val Q.val _).trans
        (A.mixedMatrix_heights_pair basis H D hH hD rH rD Q.val P.val P.property.1 P.property.2).symm)

/-- A smaller normal fan in any reference slot can annul a facet coefficient.
For distinct rays, the coefficient is always nonnegative, including for
flat reference bodies. -/
theorem mixedMatrix_offdiag_nonnegative (A : SimpleFacetChart (m+3) ι) (basis : A.Basis)
    (H : Body (m+3)) (D : Fin m → Body (m+3)) {i j : ι} (ne : i ≠ j) :
    0 ≤ A.mixedMatrix basis H D i j := by
  let u := A.normal i
  have inc := (basis_facet_variation A.body (basis.body j) A.normal (A.heights A.body)
    A.present (fun x hx => (A.simple x hx).1) (basis.coarser j) (basis.positive j)
    j (basis.height j) i ne).1
  change 0 ≤ facetRow H D u (basis.body j) - basis.scale j * facetRow H D u A.body
  rw [← facetRow_smul H D u _ (basis.positive j).le]
  apply sub_nonneg.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mixedVolume_mono_of_area (mixedAreaMeasure_represents _)
  rw [projectedFace_smul A.body u (basis.positive j)]
  exact inc

/-- The signed quadratic form of the chart matrix is nonpositive on the
hyperplane with zero mixed pairing against `L`. Equality means the whole
matrix annihilates the height vector. The comparison body can be flat. -/
theorem mixedMatrix_primitive_rigidity (A : SimpleFacetChart (m+3) ι) (basis : A.Basis)
    (H : Body (m+3)) (D : Fin m → Body (m+3)) (hH : IsPolytope H)
    (hD : ∀ i, IsPolytope (D i)) (rH : faceRefines A.body H)
    (rD : ∀ i, faceRefines A.body (D i)) (L : Body (m+3)) (hL : IsPolytope L)
    (rL : faceRefines A.body L) (pos : 0 < afVolume L L (Fin.cons H D)) (v : ι → ℝ)
    (primitive : v ⬝ᵥ (A.mixedMatrix basis H D *ᵥ A.heights L) = 0) :
    v ⬝ᵥ (A.mixedMatrix basis H D *ᵥ v) ≤ 0 ∧
      (v ⬝ᵥ (A.mixedMatrix basis H D *ᵥ v) = 0 ↔ A.mixedMatrix basis H D *ᵥ v = 0) := by
  let M := A.mixedMatrix basis H D
  let C : Fin (m+1) → Body (m+3) := Fin.cons H D
  have pair (S T : Body (m+3)) (pT : IsPolytope T) (rT : faceRefines A.body T) :
      A.heights S ⬝ᵥ (M *ᵥ A.heights T) = afVolume S T C :=
    A.mixedMatrix_heights_pair basis H D hH hD rH rD S T pT rT
  obtain ⟨P,c,hc,pP,rP,_,coord⟩ := signed_support_realization A.body
    (fun j => (A.normal j).val) (A.heights A.body) A.height_pos A.present A.poly A.simple v
  let Q : Body (m+3) := c • A.body
  have pQ : IsPolytope Q := A.poly.smul c
  have rQ : faceRefines A.body Q := (faceRefines.refl A.body).smul hc.le
  have represented : v = A.heights P - A.heights Q := by
    funext i
    change v i = h P (A.normal i).val - h (c • A.body) (A.normal i).val
    rw [h_smul hc.le,coord i rfl]
    change v i = v i + c * A.heights A.body i - c * A.heights A.body i
    ring
  change v ⬝ᵥ (M *ᵥ A.heights L) = 0 at primitive
  rw [represented,sub_dotProduct,pair P L hL rL,pair Q L hL rL] at primitive
  have form : v ⬝ᵥ (M *ᵥ v) = afVolume P P C - 2*afVolume P Q C + afVolume Q Q C := by
    rw [represented,mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,
      pair P P pP rP,pair P Q pQ rQ,pair Q P pP rP,pair Q Q pQ rQ,afVolume_comm Q P]
    ring
  have F5 := primitive_signed_form_and_kernel C P Q L pos (sub_eq_zero.mp primitive)
  change v ⬝ᵥ (M *ᵥ v) ≤ 0 ∧ (v ⬝ᵥ (M *ᵥ v) = 0 ↔ M *ᵥ v = 0)
  rw [form]
  refine ⟨F5.1,?_⟩
  rw [F5.2,represented]
  exact (A.mixedMatrix_kernel_iff_area basis H D hH hD rH rD P Q pP pQ rP rQ).symm

/-- Picone's bound on each polytopal frame, with its equality condition
on every positive ridge. -/
theorem mixedMatrix_picone (A : SimpleFacetChart (m+3) ι) (basis : A.Basis)
    (H : Body (m+3)) (D : Fin m → Body (m+3)) (hH : IsPolytope H)
    (hD : ∀ i, IsPolytope (D i)) (rH : faceRefines A.body H)
    (rD : ∀ i, faceRefines A.body (D i)) (p f : ι → ℝ) (hp : ∀ i, 0 < p i) :
    let M := A.mixedMatrix basis H D
    f ⬝ᵥ (M *ᵥ f) ≤ ∑ i, f i^2/p i*(M *ᵥ p) i ∧
      (f ⬝ᵥ (M *ᵥ f) = ∑ i, f i^2/p i*(M *ᵥ p) i ↔
        ∀ i j, 0 < M i j → f i/p i = f j/p j) :=
  facet_picone _ (A.mixedMatrix_symmetric basis H D hH hD rH rD)
    (fun _ _ => A.mixedMatrix_offdiag_nonnegative basis H D) p f hp

end AFEquality.FacetMatrix.SimpleFacetChart
