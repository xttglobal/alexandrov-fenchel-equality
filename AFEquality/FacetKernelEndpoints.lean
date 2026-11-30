/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SimpleKernelInduction

noncomputable section
namespace AFEquality.FacetMatrix.SimpleFacetChart
open Set Matrix MeasureTheory
open scoped Pointwise RealInnerProductSpace Matrix NNReal
variable {m n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Equality of the canonical mixed area measures is equivalent to equality of
all mixed pairings, with arbitrary compact convex test bodies. -/
theorem area_eq_iff_pairings (P Q : Body (m+2)) (C : Fin m → Body (m+2)) :
    (mixedAreaMeasure (Fin.cons P C)).toMeasure = (mixedAreaMeasure (Fin.cons Q C)).toMeasure ↔
    ∀ T, afVolume T P C = afVolume T Q C := by
  let μ := fun Y : Body (m+2) => (mixedAreaMeasure (Fin.cons Y C)).toMeasure
  have area (Y) : IsMixedAreaMeasure (Fin.cons Y C) (μ Y) := mixedAreaMeasure_represents _
  letI : ∀ Y, IsFiniteMeasure (μ Y) := fun Y => (area Y).1
  change μ P = μ Q ↔ _
  constructor
  · intro eq T
    have h := (area P).2 T
    rw [eq,(area Q).2] at h
    exact ((mul_right_inj' (by positivity : ((m+2:ℕ):ℝ) ≠ 0)).mp h).symm
  · intro eq
    apply measure_ext_support
    intro T
    rw [(area P).2,(area Q).2]
    exact congrArg (fun a : ℝ => ((m+2:ℕ):ℝ)*a) (eq T)

theorem area_eq_iff_translate (A : SimpleFacetChart (m+2) ι) (C : Fin m → Body (m+2))
    (pen : ∀ j, A.positivePencil (C j)) (P Q : Body (m+2)) (pP : IsPolytope P)
    (pQ : IsPolytope Q) (rP : faceRefines A.body P) (rQ : faceRefines A.body Q) :
    (mixedAreaMeasure (Fin.cons P C)).toMeasure = (mixedAreaMeasure (Fin.cons Q C)).toMeasure ↔
      ∃ z, P = Q+pointBody z := by
  rw [area_eq_iff_pairings]
  exact ⟨translate_of_equal_pairings m A C P Q pen pP pQ rP rQ,fun ⟨z,e⟩ T => e ▸ afVolume_translate_right T Q C z⟩

/-- With positive summands, a mixed facet matrix on a simple chart has
precisely the ambient translations in its kernel. -/
theorem positivePencil_kernel (A : SimpleFacetChart (m+3) ι) (basis : A.Basis)
    (H : Body (m+3)) (D : Fin m → Body (m+3)) (hH : A.positivePencil H) (hD : ∀ j, A.positivePencil (D j)) :
    LinearMap.ker (A.mixedMatrix basis H D).mulVecLin = LinearMap.range A.translations := by
  ext v
  constructor
  · intro hv
    obtain ⟨X,a,ha,pX,rX,_,coord⟩ := signed_support_realization A.body
      (fun j => (A.normal j).val) (A.heights A.body) A.height_pos A.present A.poly A.simple v
    let Y := a • A.body
    have rY : faceRefines A.body Y := (faceRefines.refl _).smul ha.le
    have sig : A.heights X - A.heights Y = v := by
      funext j
      change h X (A.normal j).val-h (a • A.body) (A.normal j).val = _
      rw [h_smul ha.le,coord j rfl]
      simp [heights]
    have mat := A.mixedMatrix_kernel_iff_area basis H D (A.positivePencil_poly hH)
      (fun j => A.positivePencil_poly (hD j)) (A.positivePencil_coarser hH)
      (fun j => A.positivePencil_coarser (hD j)) X Y pX (A.poly.smul _) rX rY
    have me := mat.mp (sig ▸ hv)
    obtain ⟨z,eq⟩ := (A.area_eq_iff_translate (Fin.cons H D) (Fin.cases hH hD) X Y pX (A.poly.smul _) rX rY).mp me
    refine ⟨z,funext fun i => ?_⟩
    rw [← sig]
    change ⟪(A.normal i).val,z⟫ = h X (A.normal i).val - h Y (A.normal i).val
    rw [eq,h_add,h_point]
    ring
  · rintro ⟨z,rfl⟩
    exact A.mixedMatrix_translation basis H D z

end AFEquality.FacetMatrix.SimpleFacetChart
