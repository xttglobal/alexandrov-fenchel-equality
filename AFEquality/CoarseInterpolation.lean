/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CoarseResidual

/-! Interpolation at the normals of a fixed coarse frame. -/

noncomputable section
namespace AFEquality.FacetMatrix.SimpleFacetChart
open Set Finset MeasureTheory Matrix
open scoped Matrix NNReal
variable {m n : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def samples (A : SimpleFacetChart n ι) (f : C(Sphere n, ℝ)) : ι → ℝ := f ∘ A.normal

/-- Any vector of heights has a signed polytopal representative on the frame. -/
theorem realize_heights (A : SimpleFacetChart n ι) (v : ι → ℝ) :
    ∃ P Q : Body n, IsPolytope P ∧ IsPolytope Q ∧
      faceRefines A.body P ∧ faceRefines A.body Q ∧ A.heights P-A.heights Q = v := by
  obtain ⟨P,c,hc,pP,rP,_,coord⟩ := signed_support_realization A.body
    (fun j => (A.normal j).val) (A.heights A.body) A.height_pos A.present A.poly A.simple v
  refine ⟨P,c • A.body,pP,A.poly.smul _,rP,(faceRefines.refl _).smul hc.le,?_⟩
  funext i
  change h P _ - h (c • A.body) _ = v i
  rw [h_smul hc.le,coord i rfl]
  change v i+c*A.heights A.body i-c*A.heights A.body i = v i
  ring

/-- The dimension-normalized integral of a continuous test against the
canonical mixed area measure is the dot product against the chart masses. -/
theorem integral_chart_mass (A : SimpleFacetChart (m+3) ι) (basis : A.Basis)
    (H : Body (m+3)) (D : Fin m → Body (m+3)) (T : Body (m+3))
    (hH : IsPolytope H) (hD : ∀ i, IsPolytope (D i)) (hT : IsPolytope T)
    (rH : faceRefines A.body H) (rD : ∀ i, faceRefines A.body (D i)) (rT : faceRefines A.body T)
    (f : C(Sphere (m+3), ℝ)) :
    (∫ u, f u ∂(quadraticArea D T H)) / (m+3 : ℝ) =
      A.samples f ⬝ᵥ (A.mixedMatrix basis H D *ᵥ A.heights T) := by
  classical
  unfold quadraticArea
  rw [A.canonical_area_on_chart _ (Fin.cases hT (Fin.cases hH hD)) (Fin.cases rT (Fin.cases rH rD))]
  simp_rw [facePair_eq_weight]
  rw [integral_finsetSum_measure (fun i _ => (integrable_dirac (by simp)).smul_measure_nnreal),sum_div]
  apply sum_congr rfl
  intro i _
  rw [integral_smul_nnreal_measure,integral_dirac,A.mixedMatrix_heights basis H D _ rT]
  have nn : 0 ≤ facePair D T H (A.normal i) :=
    afVolume_nonneg_of_measure (mixedAreaMeasure_represents _) _
  change (↑(facePair D T H (A.normal i)).toNNReal : ℝ) * f (A.normal i) / _ =
    f (A.normal i) * (facePair D T H (A.normal i) / _)
  rw [Real.coe_toNNReal _ nn,mul_comm]
  ring

/-- For a coarse signed interpolant, the mixed pairing against any continuous
test is independent of the refining frame. -/
theorem transfer_coarse_pair (S : SimpleFacetChart (m+3) κ) (A : SimpleFacetChart (m+3) ι)
    (bs : S.Basis) (ba : A.Basis) (ref : faceRefines A.body S.body)
    (H : Body (m+3)) (D : Fin m → Body (m+3)) (P Q : Body (m+3))
    (hH : IsPolytope H) (hD : ∀ i, IsPolytope (D i)) (pP : IsPolytope P) (pQ : IsPolytope Q)
    (rH : faceRefines S.body H) (rD : ∀ i, faceRefines S.body (D i))
    (rP : faceRefines S.body P) (rQ : faceRefines S.body Q) (f : C(Sphere (m+3),ℝ)) :
    A.samples f ⬝ᵥ (A.mixedMatrix ba H D *ᵥ (A.heights P-A.heights Q)) =
      S.samples f ⬝ᵥ (S.mixedMatrix bs H D *ᵥ (S.heights P-S.heights Q)) := by
  have tr (T : Body (m+3)) (pT : IsPolytope T) (rT : faceRefines S.body T) :=
    (A.integral_chart_mass ba H D T hH hD pT (ref.trans rH) (fun i => ref.trans (rD i))
      (ref.trans rT) f).symm.trans (S.integral_chart_mass bs H D T hH hD pT rH rD rT f)
  rw [mulVec_sub,mulVec_sub,dotProduct_sub,dotProduct_sub,tr P pP rP,tr Q pQ rQ]

/-- Restricting a signed test primitive at the coarse body preserves that
primitive constraint and decreases its negative quadratic action. -/
theorem coarse_interpolation_action (S : SimpleFacetChart (m+3) κ) (A : SimpleFacetChart (m+3) ι)
    (bs : S.Basis) (ba : A.Basis) (ref : faceRefines A.body S.body)
    (H : Body (m+3)) (D : Fin m → Body (m+3))
    (hH : IsPolytope H) (hD : ∀ i, IsPolytope (D i))
    (rH : faceRefines S.body H) (rD : ∀ i, faceRefines S.body (D i))
    (pos : 0 < afVolume S.body S.body (Fin.cons H D)) (f : C(Sphere (m+3),ℝ))
    (prim : A.samples f ⬝ᵥ (A.mixedMatrix ba H D *ᵥ A.heights S.body) = 0) :
    S.samples f ⬝ᵥ (S.mixedMatrix bs H D *ᵥ S.heights S.body) = 0 ∧
      A.samples f ⬝ᵥ (A.mixedMatrix ba H D *ᵥ A.samples f) ≤
        S.samples f ⬝ᵥ (S.mixedMatrix bs H D *ᵥ S.samples f) := by
  let M := A.mixedMatrix ba H D
  let N := S.mixedMatrix bs H D
  obtain ⟨P,Q,pP,pQ,rP,rQ,hx⟩ := S.realize_heights (S.samples f)
  let g := sphereSupport P-sphereSupport Q
  have coarse : S.samples g = S.samples f := hx
  have tr (F : C(Sphere (m+3),ℝ)) : A.samples F ⬝ᵥ (M *ᵥ A.samples g) =
      S.samples F ⬝ᵥ (N *ᵥ S.samples f) := by
    rw [←hx]
    exact S.transfer_coarse_pair A bs ba ref H D P Q hH hD pP pQ rH rD rP rQ F
  have mass (F : C(Sphere (m+3),ℝ)) : A.samples F ⬝ᵥ (M *ᵥ A.heights S.body) =
      S.samples F ⬝ᵥ (N *ᵥ S.heights S.body) :=
    (A.integral_chart_mass ba H D _ hH hD S.poly (ref.trans rH) (fun i => ref.trans (rD i))
      ref F).symm.trans (S.integral_chart_mass bs H D _ hH hD S.poly rH rD (.refl _) F)
  have cen := (mass f).symm.trans prim
  refine ⟨cen,?_⟩
  have eprim : (A.samples f-A.samples g) ⬝ᵥ (M *ᵥ A.heights S.body) = 0 := by
    rw [sub_dotProduct,mass,mass,coarse,sub_self]
  have neg := (A.mixedMatrix_primitive_rigidity ba H D hH hD (ref.trans rH)
    (fun i => ref.trans (rD i)) S.body S.poly ref pos _ eprim).1
  have sym := A.mixedMatrix_symmetric ba H D hH hD (ref.trans rH) (fun i => ref.trans (rD i))
  have swap : A.samples g ⬝ᵥ (M *ᵥ A.samples f) = A.samples f ⬝ᵥ (M *ᵥ A.samples g) := by
    simpa only [M,sym.eq] using dotProduct_transpose_mulVec M (A.samples g) (A.samples f)
  change (A.samples f-A.samples g) ⬝ᵥ (M *ᵥ (A.samples f-A.samples g)) ≤ 0 at neg
  rw [mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,swap,tr f,tr g,coarse] at neg
  linarith only [neg]

end AFEquality.FacetMatrix.SimpleFacetChart
