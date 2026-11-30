/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ProjectedSimpleChart
import AFEquality.FacetKernelDescent

noncomputable section
namespace AFEquality.FacetMatrix.SimpleFacetChart
open Set
open scoped Pointwise RealInnerProductSpace NNReal
variable {n m : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem labels_nonempty (A : SimpleFacetChart (n+1) ι) : Nonempty ι := by
  classical
  by_contra h
  letI : IsEmpty ι := not_nonempty_iff.mp h
  obtain ⟨x,hx⟩ := A.body.isCompact.extremePoints_nonempty A.body.nonempty
  obtain ⟨z,w,ne⟩ := exists_pair_ne (Space (n+1))
  exact ne ((A.simple x hx).1 (funext fun j => isEmptyElim j.val))

/-- The reference has a positive copy of the simple chart as a Minkowski
summand, with a polytopal complement on the same normal refinement. -/
def positivePencil (A : SimpleFacetChart n ι) (E : Body n) : Prop :=
  ∃ (r : ℝ) (B : Body n), 0 < r ∧ IsPolytope B ∧ faceRefines A.body B ∧ E = B+r • A.body

theorem positivePencil_poly (A : SimpleFacetChart n ι) {E : Body n} (ref : A.positivePencil E) :
    IsPolytope E := by
  obtain ⟨r,B,_,pB,_,rfl⟩ := ref
  exact pB.add (A.poly.smul r)

theorem positivePencil_coarser (A : SimpleFacetChart n ι) {E : Body n} (ref : A.positivePencil E) :
    faceRefines A.body E := by
  obtain ⟨r,B,hr,_,rB,rfl⟩ := ref
  exact rB.add ((faceRefines.refl A.body).smul hr.le)

theorem projected_coarser (A : SimpleFacetChart (n+1) ι) (P : Body (n+1))
    (ref : faceRefines A.body P) (u : Sphere (n+1)) :
    faceRefines (projectedFace A.body u) (projectedFace P u) := by
  obtain ⟨c,T,hc,_,_,eq⟩ := exists_minkowski_complement_on_simple_fan A.body P
    (fun i => (A.normal i).val) (A.heights A.body) A.height_pos A.present A.poly A.simple ref
  have proj := congrArg (fun E => projectedFace E u) eq
  change projectedFace (P+T) u = projectedFace (c • A.body) u at proj
  rw [projectedFace_add,projectedFace_smul _ _ hc] at proj
  exact ((faceRefines.refl _).smul hc.le).trans (proj ▸ faceRefines.left _ _)

private theorem smul_point {r : ℝ} (v : Space n) : r • pointBody v = pointBody (r • v) :=
  SetLike.coe_injective (show r • ({v} : Set _) = {r • v} from Set.image_singleton)

private theorem point_add_neg (v : Space n) : pointBody (-v) + pointBody v = 0 := by
  apply SetLike.coe_injective
  change ({-v} : Set _) + {v} = {0}
  simp

theorem projected_pencil (A : SimpleFacetChart (n+1) ι) {E : Body (n+1)} (pen : A.positivePencil E)
    (u : Sphere (n+1)) (z : Space n) (F : SimpleFacetChart n κ)
    (eq : F.body = projectedFace A.body u + pointBody z) : F.positivePencil (projectedFace E u) := by
  obtain ⟨r,B,hr,pB,rB,rfl⟩ := pen
  let J := projectedFace B u + pointBody (-(r • z))
  refine ⟨r,J,hr,(projectedFace_isPolytope pB _).add (isPolytope_pointBody _),?_,?_⟩
  · rw [eq]
    exact ((faceRefines.left _ _).trans (A.projected_coarser B rB u)).add (faceRefines_pointBody _ _)
  · rw [eq,projectedFace_add,projectedFace_smul _ _ hr,smul_add,smul_point]
    calc _ = (projectedFace B u + r • projectedFace A.body u) +
        (pointBody (-(r • z)) + pointBody (r • z)) := by rw [point_add_neg,add_zero]
         _ = _ := by dsimp [J]; abel

/-- A positive pencil has positive distinguished mixed volumes on all of
its projected facets, including after passage to an induced chart. -/
theorem positivePencil_facets (A : SimpleFacetChart (m+3) ι) (H : Body (m+3))
    (D : Fin m → Body (m+3)) (hH : A.positivePencil H) (hD : ∀ j, A.positivePencil (D j)) (i : ι) :
    0 < afVolume (projectedFace H (A.normal i)) (projectedFace H (A.normal i))
      (fun j => projectedFace (D j) (A.normal i)) := by
  obtain ⟨r,B,hr,pB,rB,eq⟩ := hH
  have full : (interior (projectedFace H (A.normal i) : Set (Space (m+2)))).Nonempty := by
    have fi := projectedFace_interior_of_simple A.body A.normal (A.heights A.body) A.present
      (fun x hx => (A.simple x hx).2) i rfl
    rw [eq,projectedFace_add,projectedFace_smul _ _ hr]
    obtain ⟨x,hx⟩ := (projectedFace B (A.normal i)).nonempty
    obtain ⟨y,hy⟩ := fi
    refine ⟨x+r • y,mem_interior_body_add _ _ hx ?_⟩
    rw [ConvexBody.coe_smul,interior_smul₀ hr.ne']
    exact smul_mem_smul_set hy
  apply facetRow_self_positive A.body H D (A.normal i) full (A.positivePencil_coarser ⟨r,B,hr,pB,rB,eq⟩)
  intro j Y refY
  have pen : ∀ j, A.positivePencil ((Fin.cons H D : Fin (m+1) → Body (m+3)) j) :=
    Fin.cases ⟨r,B,hr,pB,rB,eq⟩ hD
  obtain ⟨s,J,hs,_,_,e⟩ := pen j
  exact summand_of_positive_pencil A.body _ Y (fun i => (A.normal i).val) (A.heights A.body)
    A.height_pos A.present A.poly A.simple refY ⟨s,J,hs,e⟩

/-- The same signed Minkowski sum determines the same difference of mixed
pairings before or after projection. -/
theorem pairings_of_signed_sum (P Q H X : Body (m+2)) (C : Fin m → Body (m+2))
    {t : ℝ} (ht : 0 ≤ t) (eq : P+t • H = Q+X) (T : Body (m+2)) :
    afVolume T P C = afVolume T Q C ↔ afVolume T X C = t*afVolume T H C := by
  have v := congrArg (fun Z => afVolume Z T C) eq
  change afVolume (P+t • H) T C = afVolume (Q+X) T C at v
  rw [afVolume_perturb (mixedAreaMeasure_represents _) P H ht,
    afVolume_add_of_measure (mixedAreaMeasure_represents _) Q X] at v
  rw [afVolume_comm T P,afVolume_comm T Q,afVolume_comm T X,afVolume_comm T H]
  constructor <;> intro e <;> linarith only [v,e]

end AFEquality.FacetMatrix.SimpleFacetChart
