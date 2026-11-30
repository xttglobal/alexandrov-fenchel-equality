/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GlobalDeletion
import AFEquality.DeletionMatrix
import AFEquality.DeletionEnergy
import AFEquality.VertexDeletion

/-! A single vertex deletion on a common polytope fan. -/

noncomputable section
open Matrix Set Finset
open scoped Matrix RealInnerProductSpace
namespace AFEquality.FacetMatrix.SimpleFacetChart
variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem facetRow_of_vertex (T : Body (m+3)) (D : Fin m → Body (m+3))
    (u : Sphere (m+3)) (X : Body (m+3)) (p : Space (m+3)) (vertex : exposedFace X u.val = {p}) :
    facetRow T D u X = 0 := by
  have pt : projectedFace X u = pointBody (tangentCoordinates u p) := by
    apply SetLike.coe_injective
    rw [coe_projectedFace_eq_image_tangentCoordinates,vertex,Set.image_singleton]
    rfl
  unfold facetRow afVolume
  rw [pt,mixedVolume_point (i := 0) (v := tangentCoordinates u p) (Fin.cons_zero ..),zero_div]

private theorem facetRow_with_vertex (X : Body (m+3)) (D : Fin m → Body (m+3))
    (u : Sphere (m+3)) (T : Body (m+3)) (p : Space (m+3)) (vertex : exposedFace X u.val = {p}) :
    facetRow X D u T = 0 := by
  have exchange : facetRow X D u T = facetRow T D u X := by unfold facetRow; rw [afVolume_comm]
  exact exchange.trans (facetRow_of_vertex _ _ _ _ _ vertex)

private theorem quadratic_of_signed_heights (A : SimpleFacetChart (m+3) ι) (basis : A.Basis)
    (D : Fin m → Body (m+3)) (hD : ∀ i, IsPolytope (D i)) (rD : ∀ i, faceRefines A.body (D i))
    (X : Body (m+3)) (hX : IsPolytope X) (rX : faceRefines A.body X)
    (P : Body (m+3)) (hP : IsPolytope P) (rP : faceRefines A.body P) (t : ℝ) :
    let v := A.heights P - t • A.heights A.body
    v ⬝ᵥ (A.mixedMatrix basis X D *ᵥ v) =
      afVolume P P (Fin.cons X D) - 2*t*afVolume A.body P (Fin.cons X D) +
        t^2*afVolume A.body A.body (Fin.cons X D) := by
  dsimp only
  simp only [mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,
    A.mixedMatrix_heights_pair basis X D hX hD rX rD _ P hP rP,
    A.mixedMatrix_heights_pair basis X D hX hD rX rD _ A.body A.poly (.refl _)]
  rw [afVolume_comm P A.body]
  ring

set_option maxHeartbeats 1250000 in
/-- One harmonic extension works for all boundary data. It fixes the
translations, preserves the mixed mass pairing, and decreases the negative
Alexandrov quadratic form when passing from X to Z. The reference tuple
is allowed to have flat members. -/
theorem vertex_deletion_step (A : SimpleFacetChart (m+3) ι) (basis : A.Basis)
    (D : Fin m → Body (m+3)) (hD : ∀ i, IsPolytope (D i)) (rD : ∀ i, faceRefines A.body (D i))
    (X Z : Body (m+3)) (hX : IsPolytope X) (hZ : IsPolytope Z)
    (rX : faceRefines A.body X) (rZ : faceRefines A.body Z)
    (sub : (Z : Set (Space (m+3))) ⊆ (X : Set (Space (m+3))))
    (p : Space (m+3)) (survive : ∀ x ∈ (X : Set (Space (m+3))).extremePoints ℝ, x ≠ p → x ∈ Z)
    (critical : CriticalCollection (Fin.cons X D)) :
    let M := A.mixedMatrix basis A.body D
    ∃ E : Matrix ι ι ℝ, (∀ i j, 0 ≤ E i j) ∧ (∀ i, ∃ j, 0 < E i j) ∧
      (∀ y : Space (m+3), E *ᵥ (A.translations y) = A.translations y) ∧
      (∀ b : ι → ℝ, (E *ᵥ b) ⬝ᵥ (M *ᵥ A.heights Z) = b ⬝ᵥ (M *ᵥ A.heights X)) ∧
      (∀ b : ι → ℝ, b ⬝ᵥ (A.mixedMatrix basis X D *ᵥ b) ≤
        (E *ᵥ b) ⬝ᵥ (A.mixedMatrix basis Z D *ᵥ (E *ᵥ b))) := by
  classical
  let R := A.body
  let M := A.mixedMatrix basis R D
  let Q := A.mixedMatrix basis X D
  let I : Finset ι := Finset.univ.filter fun i => exposedFace X (A.normal i).val = {p}
  have inI (i : ι) : i ∈ I ↔ exposedFace X (A.normal i).val = {p} := by simp [I]
  have outside (i : ι) (hi : i ∉ I) : A.heights Z i = A.heights X i :=
    support_eq_after_vertex_deletion X Z hX p _ sub survive (fun h => hi ((inI i).mpr h))
  have hole (i : ι) (hi : i ∈ I) : (M *ᵥ A.heights X) i = 0 :=
    (A.mixedMatrix_heights basis R D X rX i).trans (facetRow_of_vertex _ _ _ _ p ((inI i).mp hi))
  have positive : 0 < afVolume X X (Fin.cons R D) := by
    rw [swap_first_third]
    simpa using deletion_test_pair_positive (Fin.cons X D) critical 0 R ⟨0,A.centered⟩
  have symmetric := A.mixedMatrix_symmetric basis R D A.poly hD (.refl _) rD
  obtain ⟨E,nonneg,rows,keeps,van,already⟩ := global_deletion_extension M symmetric
    (fun _ _ ne => A.mixedMatrix_offdiag_nonnegative basis R D ne) I (M *ᵥ A.heights X) hole
    (A.mixedMatrix_primitive_rigidity basis R D A.poly hD (.refl _) rD X hX rX positive)
    A.normal (A.mixedMatrix_translation basis R D)
  refine ⟨E,nonneg,rows,fun y => already (A.translations y) (fun i _ =>
    congrFun (A.mixedMatrix_translation basis R D y) i),
    deletion_preserves_pairing M E symmetric I (A.heights X) (A.heights Z) outside hole keeps van,?_⟩
  have rowzero (i : ι) (hi : i ∈ I) (j : ι) : Q i j = 0 := by
    change facetRow X D (A.normal i) (basis.body j) - basis.scale j * facetRow X D (A.normal i) R = 0
    simp only [facetRow_with_vertex X D _ _ p ((inI i).mp hi),mul_zero,sub_zero]
  have dotSame (b w : ι → ℝ) : (E *ᵥ b) ⬝ᵥ (Q *ᵥ w) = b ⬝ᵥ (Q *ᵥ w) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ I
    · have zero : (Q *ᵥ w) i = 0 := Finset.sum_eq_zero fun j _ => by
        change Q i j * w j = 0
        rw [rowzero i hi j,zero_mul]
      rw [zero,mul_zero,mul_zero]
    · rw [keeps b i hi]
  intro b
  let w := E *ᵥ b
  have qsym := A.mixedMatrix_symmetric basis X D hX hD rX rD
  have swap (x y : ι → ℝ) : x ⬝ᵥ (Q *ᵥ y) = y ⬝ᵥ (Q *ᵥ x) := by
    have trans : Q.transpose = Q := qsym.eq
    simpa only [trans] using dotProduct_transpose_mulVec Q x y
  have preserve : w ⬝ᵥ (Q *ᵥ w) = b ⬝ᵥ (Q *ᵥ b) :=
    (dotSame b w).trans ((swap b w).trans (dotSame b b))
  obtain ⟨P,t,_,hP,rP,_,coords⟩ := signed_support_realization R
    (fun i => (A.normal i).val) (A.heights R) A.height_pos A.present A.poly A.simple w
  have repr : w = A.heights P - t • A.heights R := by
    funext i
    change w i = h P (A.normal i).val - t*A.heights R i
    rw [coords i rfl]
    ring
  have decrease := A.harmonic_deletion_energy basis D hD rD P hP rP t X Z sub (by
    intro i hi
    rw [← repr]
    exact van b i (by by_contra h; exact hi.ne (outside i h)))
  rw [← preserve]
  change w ⬝ᵥ (Q *ᵥ w) ≤ w ⬝ᵥ (A.mixedMatrix basis Z D *ᵥ w)
  rw [repr,A.quadratic_of_signed_heights basis D hD rD X hX rX P hP rP t,
    A.quadratic_of_signed_heights basis D hD rD Z hZ rZ P hP rP t]
  exact decrease

end AFEquality.FacetMatrix.SimpleFacetChart
