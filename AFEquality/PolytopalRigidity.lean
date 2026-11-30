/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.OrdinaryInequality
import AFEquality.Sufficiency

noncomputable section
namespace AFEquality.FacetMatrix
open Set Matrix MeasureTheory
open scoped Matrix RealInnerProductSpace Pointwise

variable {n m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace SimpleFacetChart

def heights (A : SimpleFacetChart n ι) (P : Body n) : ι → ℝ := fun i => h P (A.normal i).val

/-- A realized support basis and its height shifts on an irredundant chart. -/
structure Basis (A : SimpleFacetChart n ι) where
  body : ι → Body n
  scale : ι → ℝ
  positive : ∀ i, 0 < scale i
  poly : ∀ i, IsPolytope (body i)
  coarser : ∀ i, faceRefines A.body (body i)
  height : ∀ i j, A.heights (body i) j = (if j=i then 1 else 0) + scale i * A.heights A.body j

theorem exists_basis (A : SimpleFacetChart n ι) : Nonempty A.Basis := by
  obtain ⟨X,a,pos,poly,ref,coord⟩ := exists_support_basis A.body (fun i => (A.normal i).val)
    (A.heights A.body) A.height_pos A.present A.poly A.simple
  exact ⟨⟨X,a,pos,poly,fun i => (ref i).1,fun i j => coord i j rfl⟩⟩

def mixedMatrix (A : SimpleFacetChart (m+3) ι) (basis : A.Basis)
    (H : Body (m+3)) (D : Fin m → Body (m+3)) : Matrix ι ι ℝ :=
  supportMatrix A.body H D A.normal basis.body basis.scale

theorem mixedMatrix_heights (A : SimpleFacetChart (m+3) ι) (basis : A.Basis)
    (H : Body (m+3)) (D : Fin m → Body (m+3)) (P : Body (m+3)) (ref : faceRefines A.body P) (i : ι) :
    (A.mixedMatrix basis H D *ᵥ A.heights P) i = facetRow H D (A.normal i) P :=
  supportMatrix_mulVec A.body H D A.normal (A.heights A.body) A.present
    (fun x hx => (A.simple x hx).1) basis.body basis.scale (fun j => (basis.positive j).le)
    basis.coarser (fun j k _ => basis.height j k) P ref i

/-- The differentiating support tests isolate the coordinate of a signed
facet-mass vector at each individual ray. -/
theorem dot_heights_separate (A : SimpleFacetChart n ι) (basis : A.Basis) (w : ι → ℝ)
    (vanishes : ∀ T : Body n, A.heights T ⬝ᵥ w = 0) : w = 0 := by
  classical
  funext i
  have he : A.heights (basis.body i) = Pi.single i 1 + basis.scale i • A.heights A.body := by
    funext j
    rw [basis.height]
    by_cases hj : j=i <;> simp [hj]
  have h := vanishes (basis.body i)
  rw [he,add_dotProduct,smul_dotProduct,single_dotProduct,vanishes,smul_zero,add_zero,one_mul] at h
  exact h

/-- On the entire support cone of a simple refining chart, the kernel
of the finite matrix is exactly equality of the mixed area measures.
All compact convex bodies are available as integration tests. -/
theorem mixedMatrix_kernel_iff_area (A : SimpleFacetChart (m+3) ι) (basis : A.Basis)
    (H : Body (m+3)) (D : Fin m → Body (m+3)) (hH : IsPolytope H) (hD : ∀ i, IsPolytope (D i))
    (rH : faceRefines A.body H) (rD : ∀ i, faceRefines A.body (D i))
    (P Q : Body (m+3)) (pP : IsPolytope P) (pQ : IsPolytope Q)
    (rP : faceRefines A.body P) (rQ : faceRefines A.body Q) :
    A.mixedMatrix basis H D *ᵥ (A.heights P - A.heights Q) = 0 ↔
      (mixedAreaMeasure (Fin.cons P (Fin.cons H D))).toMeasure =
      (mixedAreaMeasure (Fin.cons Q (Fin.cons H D))).toMeasure := by
  let M := A.mixedMatrix basis H D
  let C : Fin (m+1) → Body (m+3) := Fin.cons H D
  let w := M *ᵥ (A.heights P - A.heights Q)
  have pair (T L : Body (m+3)) (pL : IsPolytope L) (rL : faceRefines A.body L) :
      A.heights T ⬝ᵥ (M *ᵥ A.heights L) = afVolume T L C := by
    change ∑ i, h T (A.normal i).val * (A.mixedMatrix basis H D *ᵥ A.heights L) i = _
    simp_rw [A.mixedMatrix_heights basis H D L rL]
    exact mixed_pairing_from_rows A.body H D A.normal (A.heights A.body) A.present A.centered A.injective
      (fun x hx => (A.simple x hx).1) hH hD rH rD T L pL rL
  have value (T : Body (m+3)) : A.heights T ⬝ᵥ w = afVolume T P C - afVolume T Q C := by
    change A.heights T ⬝ᵥ (M *ᵥ (A.heights P - A.heights Q)) = _
    rw [Matrix.mulVec_sub,dotProduct_sub,pair T P pP rP,pair T Q pQ rQ]
  let μ := fun L : Body (m+3) => (mixedAreaMeasure (Fin.cons L C)).toMeasure
  have area (L : Body (m+3)) : IsMixedAreaMeasure (Fin.cons L C) (μ L) := mixedAreaMeasure_represents _
  constructor
  · intro hz
    change w = 0 at hz
    change μ P = μ Q
    letI : IsFiniteMeasure (μ P) := (area P).1
    letI : IsFiniteMeasure (μ Q) := (area Q).1
    apply measure_ext_support
    intro T
    have val := value T
    rw [hz,dotProduct_zero] at val
    rw [(area P).2,(area Q).2]
    exact congrArg (fun r : ℝ => ((m+3:ℕ):ℝ)*r) (sub_eq_zero.mp val.symm)
  · intro eq
    change μ P = μ Q at eq
    apply A.dot_heights_separate basis w
    intro T
    have e := (area P).2 T
    rw [eq,(area Q).2] at e
    exact (value T).trans (sub_eq_zero.mpr ((mul_right_inj' (by positivity : ((m+3:ℕ):ℝ) ≠ 0)).mp e).symm)

/-- The Euclidean translation modes are always killed by the geometric
facet matrix, with no dimension assumption on the reference polytopes. -/
theorem mixedMatrix_translation (A : SimpleFacetChart (m+3) ι) (basis : A.Basis)
    (H : Body (m+3)) (D : Fin m → Body (m+3)) (x : Space (m+3)) :
    A.mixedMatrix basis H D *ᵥ (fun i => ⟪(A.normal i).val,x⟫) = 0 := by
  have he : (fun i => ⟪(A.normal i).val,x⟫) = A.heights (pointBody x) := funext fun i => (h_point _ _).symm
  rw [he]
  funext i
  rw [A.mixedMatrix_heights basis H D _ (faceRefines_pointBody A.body x) i,facetRow,projectedFace_pointBody]
  change mixedVolume (Fin.cons (pointBody _) _) / _ = 0
  rw [mixedVolume_point (i := 0) (v := tangentCoordinates (A.normal i) x) (Fin.cons_zero ..),zero_div]

/-- Evaluation on the facet normals embeds Euclidean translations into the
space of support perturbations. -/
def translations (A : SimpleFacetChart n ι) : Space n →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.pi (fun i => (innerSL ℝ (A.normal i).val).toLinearMap)

theorem translations_injective (A : SimpleFacetChart n ι) : Function.Injective A.translations := by
  obtain ⟨z,hz⟩ := A.body.isCompact.extremePoints_nonempty A.body.nonempty
  intro x y eq
  apply (A.simple z hz).1
  exact funext fun j => congrFun eq j.val

/-- For a chart with exactly one more facet than the ambient dimension,
every nonzero mixed facet matrix has precisely the translation kernel. -/
theorem simplex_kernel (A : SimpleFacetChart (m+3) ι) (basis : A.Basis)
    (H : Body (m+3)) (D : Fin m → Body (m+3)) (card : Fintype.card ι = m+4)
    (nonzero : ∃ w, A.mixedMatrix basis H D *ᵥ w ≠ 0) :
    LinearMap.ker (A.mixedMatrix basis H D).mulVecLin = LinearMap.range A.translations := by
  classical
  let L := (A.mixedMatrix basis H D).mulVecLin
  have incl : LinearMap.range A.translations ≤ LinearMap.ker L := by
    rintro _ ⟨x,rfl⟩
    exact A.mixedMatrix_translation basis H D x
  have proper : LinearMap.ker L < ⊤ := lt_top_iff_ne_top.mpr (by
    intro eq
    obtain ⟨w,hw⟩ := nonzero
    exact hw (show w ∈ LinearMap.ker L from eq ▸ Submodule.mem_top))
  have dim := Submodule.finrank_lt_finrank_of_lt proper
  rw [finrank_top,Module.finrank_pi,card] at dim
  apply (Submodule.eq_of_le_of_finrank_le incl ?_).symm
  rw [LinearMap.finrank_range_of_inj A.translations_injective,finrank_euclideanSpace_fin]
  omega

/-- Necessity of translation for a simplex support chart. Positive
mixed volume is enough even when individual references are flat. -/
theorem simplex_area_iff_translate (A : SimpleFacetChart (m+3) ι) (basis : A.Basis)
    (H : Body (m+3)) (D : Fin m → Body (m+3)) (hH : IsPolytope H) (hD : ∀ i, IsPolytope (D i))
    (rH : faceRefines A.body H) (rD : ∀ i, faceRefines A.body (D i)) (card : Fintype.card ι = m+4)
    (positive : 0 < afVolume A.body A.body (Fin.cons H D))
    (P Q : Body (m+3)) (pP : IsPolytope P) (pQ : IsPolytope Q)
    (rP : faceRefines A.body P) (rQ : faceRefines A.body Q) :
    (mixedAreaMeasure (Fin.cons P (Fin.cons H D))).toMeasure =
      (mixedAreaMeasure (Fin.cons Q (Fin.cons H D))).toMeasure ↔
      ∃ x : Space (m+3), P = Q+pointBody x := by
  let M := A.mixedMatrix basis H D
  have nz : ∃ w, M *ᵥ w ≠ 0 := by
    refine ⟨A.heights A.body,fun zero => ?_⟩
    have eq := mixed_pairing_from_rows A.body H D A.normal (A.heights A.body) A.present A.centered A.injective
      (fun x hx => (A.simple x hx).1) hH hD rH rD A.body A.body A.poly (faceRefines.refl _)
    have vals (i) : facetRow H D (A.normal i) A.body = 0 :=
      (A.mixedMatrix_heights basis H D A.body (faceRefines.refl _) i).symm.trans (congrFun zero i)
    simp only [vals,mul_zero,Finset.sum_const_zero] at eq
    exact positive.ne eq
  rw [← A.mixedMatrix_kernel_iff_area basis H D hH hD rH rD P Q pP pQ rP rQ]
  change A.heights P - A.heights Q ∈ LinearMap.ker M.mulVecLin ↔ _
  rw [A.simplex_kernel basis H D card nz]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x,eq_of_support_on_simple_fan A.body P (Q+pointBody x) (fun i => (A.normal i).val)
      (A.heights A.body) A.present (fun z hz => (A.simple z hz).1) rP
      (rQ.add (faceRefines_pointBody A.body x)) ?_⟩
    intro i _
    have v := congrFun hx i
    change ⟪(A.normal i).val,x⟫ = h P (A.normal i).val - h Q (A.normal i).val at v
    rw [h_add,h_point]
    linarith
  · rintro ⟨x,rfl⟩
    refine ⟨x,funext fun i => ?_⟩
    change ⟪(A.normal i).val,x⟫ = h (Q+pointBody x) (A.normal i).val - h Q (A.normal i).val
    rw [h_add,h_point]
    ring

end SimpleFacetChart
end AFEquality.FacetMatrix
