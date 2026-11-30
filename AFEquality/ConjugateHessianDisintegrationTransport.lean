/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ConjugateHessianDisintegrationBox

/-! The planar Hessian of every primal slice, with the pencil on primal labels. -/

noncomputable section
namespace AFEquality.ConjugateHessianDisintegration
open Set Filter MeasureTheory Matrix Extrusion Extrusion.WallLeaf WallEdge
open scoped Topology RealInnerProductSpace
variable {K : Set (Space 2)}

/-- The precise preimage needed for a Borel subset of one primal slice. -/
theorem slope_preimage (S T : Slice K) {Y D : Set (Space 2)} {t : Space 2 → Space 2}
    (ins : Y ⊆ K) (inside : ∀ y ∈ Y, t y ∈ K)
    (move : ∀ y ∈ Y, subgradOn K S.f y = subgradOn K T.f (t y))
    (inc : D ⊆ t '' Y) :
    T.point ⁻¹' D = S.point ⁻¹' (t ⁻¹' D ∩ Y) := by
  ext p
  constructor
  · intro hp
    obtain ⟨y,hy,he⟩ := inc hp
    have hs : innerSL ℝ p ∈ subgradOn K S.f y := (move y hy).symm ▸ (T.point_eq_iff (inside y hy)).mp he.symm
    have eq := (S.point_eq_iff (ins hy)).mpr hs
    change t (S.point p) ∈ D ∧ S.point p ∈ Y
    rw [eq]
    exact ⟨he ▸ hp,hy⟩
  · rintro ⟨ht,hy⟩
    have hs := (S.point_eq_iff (ins hy)).mp (rfl : S.point p=S.point p)
    have eq := (T.point_eq_iff (inside _ hy)).mpr ((move _ hy) ▸ hs)
    change T.point p ∈ D
    rwa [eq]

/-- Entrywise transport from the dual endpoints for the original planar
Hessian on each Borel subset of the horizontal section. -/
theorem slice_transport (F : ℝ → Slice K) (V W : MixedChartWindow 2) (i j : Fin 3)
    (w : Space 2 → Space 2) {Y : Set (Space 2)} (oY : IsOpen Y) (inK : Y ⊆ K)
    {a : ℝ} (ha : 0<a) (s : ℝ)
    (chart : ∀ h ∈ ({s,-a,a} : Set ℝ), ∀ y ∈ Y, y+h • w y ∈ K ∧
      subgradOn K (F 0).f y = subgradOn K (F h).f (y+h • w y))
    (sub : (F 0).point ⁻¹' Y ⊆ interior W.region)
    (f : V.Entry) {D : Set (Space 2)} (ms : MeasurableSet D)
    (pr : D ⊆ interior V.region) (ins : D ⊆ interior K)
    (hf : ∀ x ∈ D, f.val =ᶠ[𝓝 x] (F s).f)
    (reach : D ⊆ (fun y => y+s • w y) '' Y)
    (mD : MeasurableSet ((fun y => y+s • w y) ⁻¹' D ∩ Y)) (i₁ i₂ : Fin 2) :
    let g := (F 0).point
    let G := g ⁻¹' Y
    let β := labelMeasure W j (F (-a)) (F a) g G
    let L := endpointDensity W j (F (-a)) g G β
    let R := endpointDensity W j (F a) g G β
    planarHessian V i f i₁ i₂ D = ∫ y in (fun y => y+s • w y) ⁻¹' D ∩ Y,
      PolarPair.cofactor (intercept (L y) (R y)+s • slope a (L y) (R y)) i₁ i₂ ∂β := by
  let g := (F 0).point
  let G := g ⁻¹' Y
  let β := labelMeasure W j (F (-a)) (F a) g G
  let J := (fun y => y+s • w y) ⁻¹' D ∩ Y
  let L := endpointDensity W j (F (-a)) g G β
  let R := endpointDensity W j (F a) g G β
  have mg : Measurable g := (F 0).continuous_point.measurable
  have mG : MeasurableSet G := mg oY.measurableSet
  have move := chart s (by simp)
  have eq : (F s).point ⁻¹' D = g ⁻¹' J := slope_preimage (F 0) (F s) inK
    (fun y hy => (move y hy).1) (fun y hy => (move y hy).2) reach
  have cut : g ⁻¹' J ⊆ G := preimage_mono inter_subset_right
  have hess := planar_duality (F s) V W i j f (dualEntry W (F s)) ms pr ins
    (eq ▸ cut.trans sub) hf (fun _ _ => EventuallyEq.rfl) i₁ i₂
  rw [eq] at hess
  change _ = ∫ y in J, PolarPair.cofactor (intercept (L y) (R y)+s • slope a (L y) (R y)) i₁ i₂ ∂β
  rw [hess]
  let l := (a-s)/(2*a)
  let r := (a+s)/(2*a)
  have ae (i k : Fin 2) : dualHessian W j (F s) i k (g ⁻¹' J) =
      ∫ y in J, l*L y i k+r*R y i k ∂β := by
    have h := chord_pencil W j F oY inK w (s:=s) (t := -a) (u := a) (by linarith) chart sub i k (mg mD) cut
    have e₁ := endpointDensity_integral W j (F (-a)) mg mG β (Measure.le_add_right le_rfl) i k mD
    have e₂ := endpointDensity_integral W j (F a) mg mG β (Measure.le_add_left le_rfl) i k mD
    rw [endpoint_apply W j _ mg mG _ _ mD,inter_eq_left.mpr cut] at e₁ e₂
    have iL : Integrable (fun y => L y i k) β := SignedMeasure.integrable_rnDeriv _ _
    have iR : Integrable (fun y => R y i k) β := SignedMeasure.integrable_rnDeriv _ _
    change (∫ y in J, L y i k ∂β) = _ at e₁
    change (∫ y in J, R y i k ∂β) = _ at e₂
    rw [integral_add (iL.const_mul l).integrableOn (iR.const_mul r).integrableOn,
      integral_const_mul,integral_const_mul,e₁,e₂]
    simpa only [l,r,sub_neg_eq_add,← two_mul a,add_comm s a] using h
  simp_rw [pencil_value ha]
  have neg (i k : Fin 2) : -(dualHessian W j (F s) i k (g ⁻¹' J)) =
      ∫ y in J, -(l*L y i k+r*R y i k) ∂β := by rw [integral_neg,ae]
  fin_cases i₁ <;> fin_cases i₂
  · exact ae 1 1
  · exact neg 1 0
  · exact neg 0 1
  · exact ae 0 0

end AFEquality.ConjugateHessianDisintegration
