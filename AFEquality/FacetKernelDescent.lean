/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FacetTranslationGluing

noncomputable section
namespace AFEquality.FacetMatrix
open Set MeasureTheory
open scoped Pointwise RealInnerProductSpace Matrix NNReal

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The proportionality factor in a positive equality case is determined by
the mixed pairing with the comparison body. -/
theorem scaled_pairings_of_equality (C : Fin m → Body (m+2)) (X H : Body (m+2)) (t : ℝ)
    (ht : 0 < t) (hH : 0 < afVolume H H C) (cross : afVolume X H C = t*afVolume H H C)
    (diag : afVolume X X C = t^2*afVolume H H C) (T : Body (m+2)) :
    afVolume T X C = t*afVolume T H C := by
  let μ := fun Y : Body (m+2) => (mixedAreaMeasure (Fin.cons Y C)).toMeasure
  have area (Y : Body (m+2)) : IsMixedAreaMeasure (Fin.cons Y C) (μ Y) := mixedAreaMeasure_represents _
  have pos : 0 < afVolume X H C := cross ▸ mul_pos ht hH
  have eq : AFEqualityCase X H C := by
    change afVolume X H C ^ 2 = afVolume X X C * afVolume H H C
    rw [cross,diag]
    ring
  obtain ⟨c,_,hc⟩ := (equality_iff_proportional_measure μ area (fun S T => AFEquality.alexandrov_fenchel m S T C) X H pos).mp eq
  have val (Y : Body (m+2)) : afVolume Y X C = (c:ℝ)*afVolume Y H C := by
    have e := (area X).2 Y
    rw [hc,integral_smul_nnreal_measure,(area H).2] at e
    change (c:ℝ)*(((m+2:ℕ):ℝ)*afVolume Y H C) = ((m+2:ℕ):ℝ)*afVolume Y X C at e
    apply mul_left_cancel₀ (show ((m+2:ℕ):ℝ) ≠ 0 by positivity)
    linear_combination -e
  have match' := val H
  rw [afVolume_comm H X,cross] at match'
  rw [← (mul_left_inj' hH.ne').mp match'] at val
  exact val T

/-- Vanishing of all pairings of the signed body X − tH descends to every
projected facet when the comparison facets have positive mixed pairing. -/
theorem SimpleFacetChart.projected_scaled_pairings (A : SimpleFacetChart (m+3) ι)
    (H X : Body (m+3)) (D : Fin m → Body (m+3)) (polyH : IsPolytope H) (polyX : IsPolytope X)
    (polyD : ∀ j, IsPolytope (D j)) (refH : faceRefines A.body H) (refX : faceRefines A.body X)
    (refD : ∀ j, faceRefines A.body (D j)) (centerH : (0 : Space (m+3)) ∈ interior (H : Set _))
    (t : ℝ) (ht : 0 < t) (null : ∀ T, afVolume T X (Fin.cons H D) = t*afVolume T H (Fin.cons H D))
    (pos : ∀ i, 0 < afVolume (projectedFace H (A.normal i)) (projectedFace H (A.normal i))
      (fun j => projectedFace (D j) (A.normal i))) (i : ι) (T : Body (m+2)) :
    afVolume T (projectedFace X (A.normal i)) (fun j => projectedFace (D j) (A.normal i)) =
      t*afVolume T (projectedFace H (A.normal i)) (fun j => projectedFace (D j) (A.normal i)) := by
  classical
  let π := fun (i : ι) (L : Body (m+3)) => projectedFace L (A.normal i)
  let E := fun i j => π i (D j)
  let V := fun (i : ι) (P Q : Body (m+3)) => afVolume (π i P) (π i Q) (E i)
  let d := (m+3 : ℝ)
  have dp : 0 < d := by dsimp [d]; positivity
  have form (W P Q : Body (m+3)) (pP : IsPolytope P) (pQ : IsPolytope Q)
      (rP : faceRefines A.body P) (rQ : faceRefines A.body Q) :
      (∑ i, A.heights W i * (V i P Q / d)) = afVolume W P (Fin.cons Q D) :=
    mixed_pairing_from_rows A.body Q D A.normal (A.heights A.body) A.present A.centered A.injective
      (fun x hx => (A.simple x hx).1) pQ polyD rQ refD W P pP rP
  let w := fun i => V i X H / d - t*(V i H H / d)
  have zero : w = 0 := A.dot_heights_separate (Classical.choice A.exists_basis) w (fun Y => by
    change ∑ i, A.heights Y i * (V i X H/d - t*(V i H H/d)) = 0
    simp_rw [mul_sub,show ∀ a b : ℝ, a*(t*b)=t*(a*b) by intros; ring]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,form Y X H polyX polyH refX refH,
      form Y H H polyH polyH refH refH,null Y,sub_self])
  have cross (i : ι) : V i X H = t*V i H H := by
    have eq := congrFun zero i
    change V i X H/d - t*(V i H H/d) = 0 at eq
    field_simp [dp.ne'] at eq
    linarith
  have localBound (i : ι) : V i X X - t^2 * V i H H ≤ 0 := by
    have af : V i X X * V i H H ≤ V i X H ^ 2 := AFEquality.alexandrov_fenchel m _ _ _
    rw [cross] at af
    apply nonpos_of_mul_nonpos_left (b := V i H H) _ (pos i)
    nlinarith only [af]
  have Wpos (i : ι) : 0 < A.heights H i := by
    apply support_pos_of_zero_mem_interior centerH
    intro eq
    simpa [eq] using mem_sphere_zero_iff_norm.mp (A.normal i).property
  have zeroSum : (∑ i, (A.heights H i * (V i X X/d) - t^2*(A.heights H i * (V i H H/d)))) = 0 := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,form H X X polyX polyX refX refX,
      swap_first_third H X X D,form H H H polyH polyH refH refH,null X,afVolume_comm X H,null H]
    ring
  have nonpos (j : ι) : A.heights H j*(V j X X/d) - t^2*(A.heights H j*(V j H H/d)) ≤ 0 := by
    have e := mul_nonpos_of_nonneg_of_nonpos (div_nonneg (Wpos j).le dp.le) (localBound j)
    linarith only [show A.heights H j/d*(V j X X-t^2*V j H H) =
      A.heights H j*(V j X X/d)-t^2*(A.heights H j*(V j H H/d)) by ring,e]
  have atI := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => nonpos j)).mp zeroSum i (Finset.mem_univ _)
  have ee : A.heights H i/d * (V i X X - t^2*V i H H) = 0 := by
    calc _ = A.heights H i*(V i X X/d)-t^2*(A.heights H i*(V i H H/d)) := by ring
         _ = 0 := atI
  have diag := sub_eq_zero.mp ((mul_eq_zero.mp ee).resolve_left (div_pos (Wpos i) dp).ne')
  exact scaled_pairings_of_equality (E i) (π i X) (π i H) t ht (pos i) (cross i) diag T

end AFEquality.FacetMatrix
