/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SupportLinear
import AFEquality.FacetReindexing
import AFEquality.Degenerate
import AFEquality.SignedFacetMatrix

noncomputable section
namespace AFEquality.FacetMatrix
open Matrix Set
open scoped Matrix RealInnerProductSpace NNReal
variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A facet mixed-volume functional on the ambient cone of compact convex
bodies, computed from the exposed face in tangential coordinates. -/
def facetRow (H : Body (m+3)) (D : Fin m → Body (m+3)) (u : Sphere (m+3))
    (P : Body (m+3)) : ℝ :=
  afVolume (projectedFace P u) (projectedFace H u) (fun i => projectedFace (D i) u) / (m+3 : ℝ)

theorem facetRow_add (H : Body (m+3)) (D : Fin m → Body (m+3)) (u : Sphere (m+3))
    (P Q : Body (m+3)) : facetRow H D u (P+Q) = facetRow H D u P + facetRow H D u Q := by
  unfold facetRow
  rw [projectedFace_add,afVolume_add_of_measure (mixedAreaMeasure_represents _) _ _,add_div]

theorem facetRow_zero (H : Body (m+3)) (D : Fin m → Body (m+3)) (u : Sphere (m+3)) :
    facetRow H D u 0 = 0 := by
  have eq := facetRow_add H D u 0 0
  rw [zero_add] at eq
  linarith

theorem facetRow_smul (H : Body (m+3)) (D : Fin m → Body (m+3)) (u : Sphere (m+3))
    (c : ℝ) (hc : 0 ≤ c) (P : Body (m+3)) : facetRow H D u (c • P) = c * facetRow H D u P := by
  rcases hc.eq_or_lt with h|h
  · subst c
    rw [show (0 : ℝ) • P = 0 from SetLike.ext' (Set.zero_smul_set P.nonempty),facetRow_zero,zero_mul]
  let C := fun i => projectedFace (D i) u
  let V := fun P => afVolume P (projectedFace H u) C
  have val : V 0 = 0 := by
    have H' := afVolume_add_of_measure (mixedAreaMeasure_represents (Fin.cons (projectedFace H u) C)) 0 0
    rw [zero_add] at H'
    change V 0 = V 0 + V 0 at H'
    linarith
  have eq := afVolume_perturb (mixedAreaMeasure_represents (Fin.cons (projectedFace H u) C)) 0 (projectedFace P u) h.le
  rw [zero_add] at eq
  change V (c • projectedFace P u) = V 0 + c * V (projectedFace P u) at eq
  rw [val,zero_add] at eq
  unfold facetRow
  rw [projectedFace_smul P u h]
  change V (c • projectedFace P u) / _ = c * (V (projectedFace P u) / _)
  rw [eq,mul_div_assoc]

/-- The mixed area integral gives the upper-dimensional bilinear pairing
exactly as the sum of the chart's weighted row values. -/
theorem mixed_pairing_from_rows (K H : Body (m+3)) (D : Fin m → Body (m+3))
    (u : ι → Sphere (m+3)) (b : ι → ℝ) (he : (K : Set _) = supportRegion (fun i => (u i).val) b)
    (h0 : (0 : Space (m+3)) ∈ interior (K : Set _)) (hu : Function.Injective u)
    (simple : ∀ x ∈ (K : Set (Space (m+3))).extremePoints ℝ,
      Function.Injective (fun y : Space (m+3) => fun i : activeSet (fun i => (u i).val) b x => ⟪(u i).val,y⟫))
    (polyH : IsPolytope H) (polyD : ∀ i, IsPolytope (D i)) (refH : faceRefines K H)
    (refD : ∀ i, faceRefines K (D i)) (P Q : Body (m+3)) (polyQ : IsPolytope Q) (refQ : faceRefines K Q) :
    ∑ i, h P (u i).val * facetRow H D (u i) Q = afVolume P Q (Fin.cons H D) := by
  let C : Fin (m+2) → Body (m+3) := Fin.cons Q (Fin.cons H D)
  have hc (j) : IsPolytope (C j) := Fin.cases polyQ (fun k => Fin.cases polyH polyD k) j
  have hr (j) : faceRefines K (C j) := Fin.cases refQ (fun k => Fin.cases refH refD k) j
  have hC := mixedVolume_on_support_chart K u b he h0 hu simple C hc hr P
  have cv (i) : mixedVolume (fun j => projectedFace (C j) (u i)) =
      afVolume (projectedFace Q (u i)) (projectedFace H (u i)) (fun j => projectedFace (D j) (u i)) := by
    apply congrArg mixedVolume
    funext j
    exact Fin.cases rfl (fun k => Fin.cases rfl (fun _ => rfl) k) j
  simp_rw [cv] at hC
  unfold facetRow
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div,hC]
  push_cast
  field_simp [afVolume,C,show (m+3 : ℝ) ≠ 0 by positivity]
  change (_ : ℝ) * mixedVolume (Fin.cons P C) = _ * mixedVolume (Fin.cons P C)
  ring

/-- Matrix of the facet mixed-volume functionals in the realized basis. -/
def supportMatrix (K H : Body (m+3)) (D : Fin m → Body (m+3)) (u : ι → Sphere (m+3))
    (X : ι → Body (m+3)) (a : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => facetRow H D (u i) (X j) - a j * facetRow H D (u i) K

theorem supportMatrix_mulVec (K H : Body (m+3)) (D : Fin m → Body (m+3))
    (u : ι → Sphere (m+3)) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion (fun i => (u i).val) b)
    (simple : ∀ x ∈ (K : Set (Space (m+3))).extremePoints ℝ,
      Function.Injective (fun y : Space (m+3) => fun i : activeSet (fun i => (u i).val) b x => ⟪(u i).val,y⟫))
    (X : ι → Body (m+3)) (a : ι → ℝ) (ha : ∀ j, 0 ≤ a j) (refX : ∀ i, faceRefines K (X i))
    (coord : ∀ j i, h K (u i).val = b i → h (X j) (u i).val = (if i=j then 1 else 0) + a j * b i)
    (Q : Body (m+3)) (refQ : faceRefines K Q) (i : ι) :
    ((supportMatrix K H D u X a) *ᵥ (fun i => h Q (u i).val)) i = facetRow H D (u i) Q := by
  have eq := value_from_support_basis K (fun i => (u i).val) b he simple X a ha refX coord
    (facetRow H D (u i)) (facetRow_zero H D (u i)) (facetRow_add H D (u i)) (facetRow_smul H D (u i)) Q refQ
  simpa only [supportMatrix,Matrix.mulVec,dotProduct,mul_comm] using eq.symm

end AFEquality.FacetMatrix
