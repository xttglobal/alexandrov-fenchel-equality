/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FacetKernelEndpoints

noncomputable section
namespace AFEquality.FacetMatrix.SimpleFacetChart
open Set Matrix MeasureTheory
open scoped Pointwise RealInnerProductSpace Matrix NNReal
variable {m n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem separate_coarser (A : SimpleFacetChart n ι) (w : ι → ℝ)
    (vanish : ∀ T, IsPolytope T → faceRefines A.body T → A.heights T ⬝ᵥ w = 0) : w = 0 := by
  let basis := Classical.choice A.exists_basis
  classical
  funext i
  have he : A.heights (basis.body i) = Pi.single i 1 + basis.scale i • A.heights A.body := by
    funext j
    rw [basis.height]
    by_cases eq : j=i <;> simp [eq]
  have eq := vanish (basis.body i) (basis.poly i) (basis.coarser i)
  rw [he,add_dotProduct,smul_dotProduct,single_dotProduct,vanish _ A.poly (faceRefines.refl _),
    smul_zero,add_zero,one_mul] at eq
  exact eq

/-- On a common chart, every null difference has a polytopal null representative
with exactly the same support values at all of the chart normals. -/
theorem realize_null_difference (A : SimpleFacetChart (m+2) ι) (C : Fin m → Body (m+2))
    (pC : ∀ j, IsPolytope (C j)) (rC : ∀ j, faceRefines A.body (C j)) (P Q : Body (m+2))
    (null : ∀ T, afVolume T P C = afVolume T Q C) :
    ∃ X Y : Body (m+2), IsPolytope X ∧ IsPolytope Y ∧ faceRefines A.body X ∧ faceRefines A.body Y ∧
      A.heights X-A.heights Y = A.heights P-A.heights Q ∧ ∀ T, afVolume T X C = afVolume T Y C := by
  classical
  obtain ⟨X,a,ha,pX,rX,_,coord⟩ := signed_support_realization A.body
    (fun i => (A.normal i).val) (A.heights A.body) A.height_pos A.present A.poly A.simple
    (A.heights P-A.heights Q)
  let Y := a • A.body
  have pY : IsPolytope Y := A.poly.smul _
  have rY : faceRefines A.body Y := (faceRefines.refl _).smul ha.le
  have sig : A.heights X - A.heights Y = A.heights P - A.heights Q := by
    funext i
    change h X (A.normal i).val - h (a • A.body) (A.normal i).val = _
    rw [h_smul ha.le,coord i rfl]
    change _ + a*h A.body (A.normal i).val-a*h A.body (A.normal i).val = _
    ring
  let W := fun (L : Body (m+2)) (i : ι) => mixedVolume (fun j =>
    projectedFace ((Fin.cons L C : Fin (m+1) → Body (m+2)) j) (A.normal i))
  let d := ((m+2:ℕ):ℝ)
  have dn : d ≠ 0 := by dsimp [d]; positivity
  have form (S L : Body (m+2)) (pL : IsPolytope L) (rL : faceRefines A.body L) :
      A.heights S ⬝ᵥ W L = d*afVolume S L C :=
    mixedVolume_on_support_chart A.body A.normal (A.heights A.body) A.present A.centered A.injective
      (fun x hx => (A.simple x hx).1) (Fin.cons L C) (Fin.cases pL pC)
      (Fin.cases rL rC) S
  have coneNull (L : Body (m+2)) (pL : IsPolytope L) (rL : faceRefines A.body L) :
      afVolume L X C = afVolume L Y C := by
    have eq := congrArg (fun v : ι → ℝ => v ⬝ᵥ W L) sig
    change (A.heights X-A.heights Y) ⬝ᵥ W L = (A.heights P-A.heights Q) ⬝ᵥ W L at eq
    simp only [sub_dotProduct,form _ L pL rL] at eq
    rw [afVolume_comm P L,afVolume_comm Q L,null] at eq
    rw [afVolume_comm L X,afVolume_comm L Y]
    exact (mul_right_inj' dn).mp (sub_eq_zero.mp (eq.trans (sub_self _)))
  have zero : W X - W Y = 0 := A.separate_coarser _ (fun L pL rL => by
    rw [dotProduct_sub,form _ X pX rX,form _ Y pY rY,coneNull L pL rL,sub_self])
  have every (T) : afVolume T X C = afVolume T Y C := by
    have eq := congrArg (fun w : ι → ℝ => A.heights T ⬝ᵥ w) zero
    change A.heights T ⬝ᵥ (W X-W Y) = A.heights T ⬝ᵥ 0 at eq
    rw [dotProduct_sub,dotProduct_zero,form _ X pX rX,form _ Y pY rY] at eq
    exact (mul_right_inj' dn).mp (sub_eq_zero.mp eq)
  exact ⟨X,Y,pX,pY,rX,rY,sig,every⟩

/-- For arbitrary compact convex test bodies, equality of mixed pairings fixes
their support difference at every normal of the positive common simple chart. -/
theorem translates_on_chart_normals (A : SimpleFacetChart (m+2) ι) (C : Fin m → Body (m+2))
    (pen : ∀ j, A.positivePencil (C j)) (P Q : Body (m+2))
    (null : ∀ T, afVolume T P C = afVolume T Q C) :
    ∃ z : Space (m+2), ∀ i, h P (A.normal i).val - h Q (A.normal i).val = ⟪(A.normal i).val,z⟫ := by
  obtain ⟨X,Y,pX,pY,rX,rY,sig,every⟩ := A.realize_null_difference C (fun j => A.positivePencil_poly (pen j))
    (fun j => A.positivePencil_coarser (pen j)) P Q null
  obtain ⟨z,eq⟩ := translate_of_equal_pairings m A C X Y pen pX pY rX rY every
  refine ⟨z,fun i => ?_⟩
  have he := congrFun sig i
  change h X (A.normal i).val-h Y (A.normal i).val = _ at he
  rw [eq,h_add,h_point] at he
  change _ - _ = _ at he
  change (A.heights P-A.heights Q) i = _
  rw [← he]
  ring

end AFEquality.FacetMatrix.SimpleFacetChart
