/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.DeletionMatrix
import AFEquality.ChartAreaDomination

/-! A fixed coarse normal frame controls all finer frames by Picone's inequality. -/

noncomputable section
namespace AFEquality.FacetMatrix.SimpleFacetChart
open Set Finset Matrix MeasureTheory
open scoped Matrix NNReal
variable {m : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem facetRow_coarse_ray (S : SimpleFacetChart (m+3) κ)
    (H : Body (m+3)) (D : Fin m → Body (m+3)) (T : Body (m+3))
    (hH : IsPolytope H) (hD : ∀ j, IsPolytope (D j)) (pT : IsPolytope T)
    (sH : faceRefines S.body H) (sD : ∀ j, faceRefines S.body (D j)) (sT : faceRefines S.body T)
    (u : Sphere (m+3)) (hn : facetRow H D u T ≠ 0) : ∃ j, S.normal j = u := by
  classical
  let C : Fin (m+2) → Body (m+3) := Fin.cons T (Fin.cons H D)
  let w (v : Sphere (m+3)) := mixedVolume (fun j => projectedFace (C j) v)
  let I := Finset.univ.image S.normal
  have pol (i) : IsPolytope (C i) := Fin.cases pT (Fin.cases hH hD) i
  have ref (i) : faceRefines S.body (C i) := Fin.cases sT (Fin.cases sH sD) i
  have on : (mixedAreaMeasure C).toMeasure = weightedAtoms I w := by
    rw [S.canonical_area_on_chart C pol ref,weightedAtoms]
    exact (Finset.sum_image (f:=fun v => (w v).toNNReal • Measure.dirac v)
      (s:=Finset.univ) (g:=S.normal) (fun _ _ _ _ e => S.injective e)).symm
  have pos : 0 < w u := by
    have nn := (polytopal_face_weights_all_tests C pol).choose_spec.1 u
    apply lt_of_le_of_ne nn
    intro zero
    apply hn
    change facePair D T H u / (m+3:ℝ) = 0
    have eval : w u = facePair D T H u := facePair_eq_weight D T H u
    rw [←eval,show w u = 0 from zero.symm,zero_div]
  obtain ⟨μ,rep,support⟩ := polytopal_area_support C pol
  have hu : u ∈ μ.support := by rw [support]; exact pos
  rw [←(mixedAreaMeasure_represents C).unique rep,on,mem_support_weightedAtoms] at hu
  obtain ⟨j,_,e⟩ := Finset.mem_image.mp hu.1
  exact ⟨j,e⟩

/-- Picone with the positive height vector `3h_S-h_R` compares the two
weighted square norms, including for data nonzero on the coarse rays. -/
theorem coarse_picone_comparison (S : SimpleFacetChart (m+3) κ) (A : SimpleFacetChart (m+3) ι)
    (basis : A.Basis) (ref : faceRefines A.body S.body)
    (H : Body (m+3)) (D : Fin m → Body (m+3))
    (hH : IsPolytope H) (hD : ∀ j, IsPolytope (D j))
    (sH : faceRefines S.body H) (sD : ∀ j, faceRefines S.body (D j))
    (shellS : ∀ u : Sphere (m+3), 1 ≤ h S.body u.val ∧ h S.body u.val ≤ 2)
    (shellA : ∀ u : Sphere (m+3), 1 ≤ h A.body u.val ∧ h A.body u.val ≤ 2)
    (e : ι → ℝ) :
    let M := A.mixedMatrix basis H D
    ∑ i, e i^2*(M *ᵥ A.heights A.body) i ≤
      18*(∑ i, e i^2*(M *ᵥ A.heights S.body) i) - 6*(e ⬝ᵥ (M *ᵥ e)) := by
  let M := A.mixedMatrix basis H D
  let p : ι → ℝ := (3:ℝ) • A.heights S.body - A.heights A.body
  have bounds (i) : 1 ≤ p i ∧ p i ≤ 6 := by
    change 1 ≤ 3*h S.body (A.normal i).val-h A.body (A.normal i).val ∧
      3*h S.body (A.normal i).val-h A.body (A.normal i).val ≤ 6
    obtain ⟨s,t⟩ := shellS (A.normal i)
    obtain ⟨v,w⟩ := shellA (A.normal i)
    constructor <;> linarith
  have pp i := zero_lt_one.trans_le (bounds i).1
  have pic := (A.mixedMatrix_picone basis H D hH hD (ref.trans sH) (fun i => ref.trans (sD i)) p e pp).1
  have mass (T : Body (m+3)) (rT : faceRefines A.body T) (i : ι) :
      0 ≤ (M *ᵥ A.heights T) i := by
    rw [show (M *ᵥ A.heights T) i = _ from A.mixedMatrix_heights basis H D T rT i]
    exact div_nonneg (afVolume_nonneg_of_measure (mixedAreaMeasure_represents _) _) (by positivity)
  have bound : (∑ i, e i^2 / p i*(M *ᵥ p) i) ≤
      3*(∑ i, e i^2*(M *ᵥ A.heights S.body) i) -
        (∑ i, e i^2*(M *ᵥ A.heights A.body) i)/6 := by
    rw [mul_sum,sum_div,←sum_sub_distrib]
    apply sum_le_sum
    intro i _
    have lo := div_le_div_of_nonneg_left (sq_nonneg (e i)) (pp i) (bounds i).2
    have hi := div_le_self (sq_nonneg (e i)) (bounds i).1
    have act : (M *ᵥ p) i = 3*(M *ᵥ A.heights S.body) i - (M *ᵥ A.heights A.body) i := by
      simp only [p,mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rw [act]
    linarith only [mul_le_mul_of_nonneg_right lo (mass _ (.refl _) i),
      mul_le_mul_of_nonneg_right hi (mass _ ref i)]
  change (∑ i, e i^2*(M *ᵥ A.heights A.body) i) ≤ _
  linarith only [pic,bound]

/-- For any finer chart the residual of interpolating on the coarse normals
costs at least one sixth its squared norm against the fine-frame area
weights. The constant works for every pair of frames in the same shell. -/
theorem coarse_residual_bound (S : SimpleFacetChart (m+3) κ) (A : SimpleFacetChart (m+3) ι)
    (basis : A.Basis) (ref : faceRefines A.body S.body)
    (H : Body (m+3)) (D : Fin m → Body (m+3))
    (hH : IsPolytope H) (hD : ∀ j, IsPolytope (D j))
    (sH : faceRefines S.body H) (sD : ∀ j, faceRefines S.body (D j))
    (shellS : ∀ u : Sphere (m+3), 1 ≤ h S.body u.val ∧ h S.body u.val ≤ 2)
    (shellA : ∀ u : Sphere (m+3), 1 ≤ h A.body u.val ∧ h A.body u.val ≤ 2)
    (e : ι → ℝ) (zero : ∀ i j, S.normal j = A.normal i → e i = 0) :
    let M := A.mixedMatrix basis H D
    (∑ i, e i^2*(M *ᵥ A.heights A.body) i) ≤ -6*(e ⬝ᵥ (M *ᵥ e)) := by
  let M := A.mixedMatrix basis H D
  have van (i) : e i^2*(M *ᵥ A.heights S.body) i = 0 := by
    by_cases z : (M *ᵥ A.heights S.body) i = 0
    · rw [z,mul_zero]
    obtain ⟨j,eq⟩ := S.facetRow_coarse_ray H D S.body hH hD S.poly sH sD (.refl _) (A.normal i)
      (fun h => z ((A.mixedMatrix_heights basis H D S.body ref i).trans h))
    simp [zero i j eq]
  have cmp := S.coarse_picone_comparison A basis ref H D hH hD sH sD shellS shellA e
  change (∑ i, e i^2*(M *ᵥ A.heights A.body) i) ≤
    18*(∑ i, e i^2*(M *ᵥ A.heights S.body) i)-6*(e ⬝ᵥ (M *ᵥ e)) at cmp
  simpa only [van,sum_const_zero,mul_zero,zero_sub,neg_mul] using cmp

end AFEquality.FacetMatrix.SimpleFacetChart
