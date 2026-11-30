/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChartDeletionStep
import AFEquality.PathTransport

/-! A path of vertex deletions on a common facet frame. Reference
slots may alternate along the path. The mixed area weights at a shared
endpoint agree by the permutation symmetry of mixed volume. -/

noncomputable section
open Matrix Set Finset
open scoped Matrix RealInnerProductSpace NNReal
namespace AFEquality.FacetMatrix.SimpleFacetChart
variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

private def pathRow (C : Fin (m+1) → Body (m+3)) (u : Sphere (m+3)) (P : Body (m+3)) :=
  mixedVolume (Fin.cons (projectedFace P u) (fun i => projectedFace (C i) u)) / (m+3:ℝ)

private theorem pathRow_perm (C : Fin (m+1) → Body (m+3)) (σ : Equiv.Perm (Fin (m+1)))
    (u : Sphere (m+3)) (P : Body (m+3)) : pathRow (C ∘ σ) u P = pathRow C u P := by
  unfold pathRow mixedVolume
  simp only [List.ofFn_cons]
  have perm := (σ.ofFn_comp_perm (fun j => projectedFace (C j) u)).cons (projectedFace P u)
  exact congrArg (fun z : ℝ => z / (m+1+1).factorial / (m+3:ℝ))
    (congrFun (volumeDifferences_perm perm) 0)

private theorem pathRow_cons (H : Body (m+3)) (D : Fin m → Body (m+3)) (u : Sphere (m+3))
    (P : Body (m+3)) : pathRow (Fin.cons H D) u P = facetRow H D u P := by
  have h : (fun j : Fin (m+1) => projectedFace ((Fin.cons H D : Fin (m+1) → Body (m+3)) j) u) =
      (Fin.cons (projectedFace H u) (fun j => projectedFace (D j) u) : Fin (m+1) → Body (m+2)) := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp
  simp only [pathRow,h,facetRow,afVolume]

/-- Mixed facet weights divided by the ambient dimension, so that a pairing
with a support vector is the canonically normalised mixed volume. -/
def pathMass (A : SimpleFacetChart (m+3) ι) (C : Fin (m+1) → Body (m+3)) :=
  fun i => pathRow C (A.normal i) A.body

def pathMatrix (A : SimpleFacetChart (m+3) ι) (basis : A.Basis)
    (C : Fin (m+1) → Body (m+3)) : Matrix ι ι ℝ :=
  fun i j => pathRow C (A.normal i) (basis.body j) - basis.scale j * pathRow C (A.normal i) A.body

theorem pathMatrix_cons (A : SimpleFacetChart (m+3) ι) (basis : A.Basis)
    (H : Body (m+3)) (D : Fin m → Body (m+3)) :
    A.pathMatrix basis (Fin.cons H D) = A.mixedMatrix basis H D := by
  ext i j
  simp only [pathMatrix,mixedMatrix,supportMatrix,pathRow_cons]

theorem pathMass_cons (A : SimpleFacetChart (m+3) ι) (basis : A.Basis)
    (H : Body (m+3)) (D : Fin m → Body (m+3)) :
    A.pathMass (Fin.cons H D) = A.mixedMatrix basis H D *ᵥ A.heights A.body := by
  funext i
  rw [A.mixedMatrix_heights basis H D A.body (.refl _) i]
  exact pathRow_cons H D _ _

/-- The geometric relation between consecutive tuples of a
vertex-deletion path, expressed in the coordinates of the slot being
changed. -/
def IsVertexDeletion (A : SimpleFacetChart (m+3) ι) (C F : Fin (m+1) → Body (m+3)) : Prop :=
  ∃ (σ : Equiv.Perm (Fin (m+1))) (X Z : Body (m+3)) (D : Fin m → Body (m+3)) (p : Space (m+3)),
    C ∘ σ = Fin.cons X D ∧ F ∘ σ = Fin.cons Z D ∧
    IsPolytope X ∧ IsPolytope Z ∧ (∀ j, IsPolytope (D j)) ∧
    faceRefines A.body X ∧ faceRefines A.body Z ∧ (∀ j, faceRefines A.body (D j)) ∧
    (Z : Set (Space (m+3))) ⊆ (X : Set (Space (m+3))) ∧
    (∀ x ∈ (X : Set (Space (m+3))).extremePoints ℝ, x ≠ p → x ∈ Z) ∧
    CriticalCollection (Fin.cons X D)

private def Extends (A : SimpleFacetChart (m+3) ι) (basis : A.Basis)
    (C F : Fin (m+1) → Body (m+3)) (E : Matrix ι ι ℝ) : Prop :=
  (∀ i j, 0 ≤ E i j) ∧ (∀ i, ∃ j, 0 < E i j) ∧
  (∀ y : Space (m+3), E *ᵥ (A.translations y) = A.translations y) ∧
  (∀ b : ι → ℝ, (E *ᵥ b) ⬝ᵥ A.pathMass F = b ⬝ᵥ A.pathMass C) ∧
  (∀ b : ι → ℝ, b ⬝ᵥ (A.pathMatrix basis C *ᵥ b) ≤
    (E *ᵥ b) ⬝ᵥ (A.pathMatrix basis F *ᵥ (E *ᵥ b)))

private theorem extends_step (A : SimpleFacetChart (m+3) ι) (basis : A.Basis)
    {C F : Fin (m+1) → Body (m+3)} (step : A.IsVertexDeletion C F) :
    ∃ E, A.Extends basis C F E := by
  obtain ⟨σ,X,Z,D,p,old,new,hX,hZ,hD,rX,rZ,rD,sub,survive,crit⟩ := step
  have form (Y : Body (m+3)) (T : Fin (m+1) → Body (m+3)) (order : T ∘ σ = Fin.cons Y D) :
      A.pathMatrix basis T = A.mixedMatrix basis Y D := by
    apply Matrix.ext
    intro i j
    dsimp only [pathMatrix,mixedMatrix,supportMatrix]
    simp_rw [← pathRow_perm T σ,order,pathRow_cons]
  have mass (Y : Body (m+3)) (T : Fin (m+1) → Body (m+3)) (order : T ∘ σ = Fin.cons Y D)
      (rY : faceRefines A.body Y) :
      A.pathMass T = A.mixedMatrix basis A.body D *ᵥ A.heights Y := by
    funext i
    rw [A.mixedMatrix_heights basis A.body D Y rY i]
    dsimp only [pathMass]
    rw [← pathRow_perm T σ,order,pathRow_cons]
    unfold facetRow
    rw [afVolume_comm]
  unfold Extends
  rw [mass X C old rX,mass Z F new rZ,form X C old,form Z F new]
  exact A.vertex_deletion_step basis D hD rD X Z hX hZ rX rZ sub p survive crit

private theorem extends_path (A : SimpleFacetChart (m+3) ι) (basis : A.Basis)
    {C F : Fin (m+1) → Body (m+3)} (path : Relation.ReflTransGen A.IsVertexDeletion C F) :
    ∃ E, A.Extends basis C F E := by
  induction path with
  | refl =>
    refine ⟨1,fun i j => ?_,fun i => ⟨i,by simp⟩,fun _ => by simp,
      fun _ => by simp,fun _ => by simp⟩
    by_cases h : i = j <;> simp [Matrix.one_apply,h]
  | tail _ step ih =>
    obtain ⟨E,nE,pE,uE,mE,qE⟩ := ih
    obtain ⟨F,nF,pF,uF,mF,qF⟩ := A.extends_step basis step
    refine ⟨F*E,fun i j => Finset.sum_nonneg (fun k _ => mul_nonneg (nF i k) (nE k j)),?_,
      fun y => by rw [← Matrix.mulVec_mulVec,uE,uF],
      fun b => by rw [← Matrix.mulVec_mulVec,mF,mE],
      fun b => by simpa only [← Matrix.mulVec_mulVec] using (qE b).trans (qF (E *ᵥ b))⟩
    intro i
    obtain ⟨k,hk⟩ := pF i
    obtain ⟨j,hj⟩ := pE k
    exact ⟨j,Finset.sum_pos' (fun l _ => mul_nonneg (nF i l) (nE l j)) ⟨k,mem_univ _,mul_pos hk hj⟩⟩

/-- The transport estimate on a path of vertex deletions of polytopes.
The same linear extension works for every test and gives the sharp
Lipschitz error with the difference of the two inverse-radius moments.
For a nearly spherical frame, the sum of the two radius errors costs
at most t²/(1+t) times the initial mass beyond the loss of mass. -/
theorem vertex_deletion_path_transport (A : SimpleFacetChart (m+3) ι) (basis : A.Basis)
    {C F : Fin (m+1) → Body (m+3)} (path : Relation.ReflTransGen A.IsVertexDeletion C F)
    (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) :
    ∃ E : Matrix ι ι ℝ, let τ := E *ᵥ ρ
      (∀ i, 0 < τ i) ∧
      (∀ b, (E *ᵥ b) ⬝ᵥ A.pathMass F = b ⬝ᵥ A.pathMass C) ∧
      (∀ b, b ⬝ᵥ (A.pathMatrix basis C *ᵥ b) ≤ (E *ᵥ b) ⬝ᵥ (A.pathMatrix basis F *ᵥ (E *ᵥ b))) ∧
      (∀ t : ℝ, 0 ≤ t → (∀ i, 1 ≤ ρ i) → (∀ i, ρ i ≤ 1+t) →
        ((∑ i, A.pathMass C i / ρ i) - ∑ i, A.pathMass F i / τ i) +
          ∑ i, A.pathMass F i * (τ i-1)^2 / τ i ≤
          2*((∑ i, A.pathMass C i)-∑ i, A.pathMass F i) + t^2/(1+t)*∑ i, A.pathMass C i) ∧
      ∀ (g : Space (m+3) → ℝ) (L : ℝ≥0), LipschitzWith L g →
        (∀ (a : ℝ) (x : Space (m+3)), 0 < a → g (a • x) = a*g x) →
        let b := fun i => g (A.normal i).val
        let Θ := (∑ i, A.pathMass C i / ρ i) - ∑ i, A.pathMass F i / τ i
        0 ≤ Θ ∧ ∑ i, A.pathMass F i * ((E *ᵥ b) i-b i)^2 / τ i ≤ (L:ℝ)^2*Θ := by
  obtain ⟨E,nE,pE,uE,mE,qE⟩ := A.extends_path basis path
  obtain ⟨positive,P,stoch,act,mass⟩ := deletion_transition_kernel E nE pE ρ
    (A.pathMass C) (A.pathMass F) hρ mE
  refine ⟨E,positive,mE,qE,?_,?_⟩
  · intro t ht lo hi
    refine path_transport_joint_error_bound _ _ _ _ ht (fun i => ?_) lo hi positive ?_
    · exact div_nonneg (mixedVolume_nonneg_of_area (mixedAreaMeasure_represents _) _) (by positivity)
    · simpa only [dotProduct,mul_comm] using mE ρ
  intro g L lip hom
  have split := mem_rowStochastic_iff_sum.mp stoch
  have nonneg (i : ι) : 0 ≤ A.pathMass F i := div_nonneg
    (mixedVolume_nonneg_of_area (mixedAreaMeasure_represents _) _) (by positivity)
  refine path_transport_facet_estimate A.normal _ _ ρ _ _ nonneg hρ positive P
    split.1 split.2 (congrFun mass) ?_ g lip hom ?_
  · intro j
    apply ext_inner_right ℝ
    intro y
    have h := congrFun (act (A.translations y)) j
    rw [uE y] at h
    simp only [sum_inner,real_inner_smul_left]
    change (∑ i, P j i * ((ρ i)⁻¹ * ⟪(A.normal i).val,y⟫)) =
      ((E *ᵥ ρ) j)⁻¹ * ⟪(A.normal j).val,y⟫
    change (∑ i, P j i * (⟪(A.normal i).val,y⟫ / ρ i)) = ⟪(A.normal j).val,y⟫ / (E *ᵥ ρ) j at h
    simpa only [div_eq_inv_mul] using h
  · exact congrFun (act (fun i => g (A.normal i).val))

end AFEquality.FacetMatrix.SimpleFacetChart
