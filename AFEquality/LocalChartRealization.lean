/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GnomonicChart
import AFEquality.BoundaryEnvelope

/-! A compact convex body realizing a locally specified finite convex function
as a gnomonic support chart. The body is the convex hull of the slopes and
intercepts of the supporting planes over the prescribed compact set. -/

noncomputable section
namespace AFEquality.Extrusion
open Set
open scoped RealInnerProductSpace
variable {n : ℕ}

/-- Local realization. The chart minorizes the function throughout
the original convexity domain and equals it on the prescribed compact set. -/
theorem exists_body_chart_eqOn (i : Fin (n+1)) {Ω K : Set (Space n)} (ho : IsOpen Ω)
    (hk : IsCompact K) (sub : K ⊆ Ω) {φ : Space n → ℝ} (hf : ConvexOn ℝ Ω φ)
    (hne : K.Nonempty) :
    ∃ B : Body (n+1), (∀ z ∈ Ω, chartFunction i B z ≤ φ z) ∧ EqOn (chartFunction i B) φ K := by
  let L := InnerProductSpace.toDual ℝ (Space n)
  let G := {v : Space n × (Space n →L[ℝ] ℝ) | v.1 ∈ K ∧ v.2 ∈ subgradOn Ω φ v.1}
  have hg : IsCompact G := compact_subgradOn_graph ho hk sub hf
  let lift (v : Space n × (Space n →L[ℝ] ℝ)) :=
    insertZero i (L.symm v.2) + (v.2 v.1-φ v.1) • EuclideanSpace.single i (1:ℝ)
  have cl : ContinuousOn lift G := by
    apply ((insertZero i).continuous_of_finiteDimensional.comp (L.symm.continuous.comp continuous_snd)).continuousOn.add
    exact ((continuous_snd.clm_apply continuous_fst).continuousOn.sub
      ((hf.continuousOn ho).comp continuousOn_fst (fun z hz => sub hz.1))).smul continuousOn_const
  have eval (v : Space n × (Space n →L[ℝ] ℝ)) (z : Space n) :
      ⟪chartVector i z,lift v⟫ = φ v.1+v.2 (z-v.1) := by
    have drop : dropCoordinate i (lift v) = L.symm v.2 := by
      ext j
      simp [lift,dropCoordinate,insertZero,Fin.succAbove_ne,PiLp.add_apply,PiLp.smul_apply]
    have last : lift v i = v.2 v.1-φ v.1 := by
      simp [lift,insertZero,PiLp.add_apply,PiLp.smul_apply]
    rw [inner_chartVector,drop,last,real_inner_comm (L.symm v.2) z,InnerProductSpace.toDual_symm_apply,map_sub]
    ring
  obtain ⟨z,hz⟩ := hne
  obtain ⟨p,hp⟩ := subgradOn_nonempty ho hf (sub hz)
  let V := lift '' G
  let B : Body (n+1) := ⟨convexHull ℝ V,convex_convexHull ℝ V,compact_convexHull (hg.image_of_continuousOn cl),
    ⟨lift (z,p),subset_convexHull ℝ V ⟨(z,p),⟨hz,hp⟩,rfl⟩⟩⟩
  have upper (y : Space n) (hy : y ∈ Ω) : chartFunction i B y ≤ φ y := by
    apply (support_le B (innerSL ℝ (chartVector i y))).mpr
    apply convexHull_min _ (convex_halfSpace_le (innerSL ℝ (chartVector i y)).toLinearMap.isLinear _)
    rintro _ ⟨⟨v,q⟩,⟨_,hq⟩,rfl⟩
    change ⟪chartVector i y,lift (v,q)⟫ ≤ φ y
    rw [eval]
    exact hq y hy
  refine ⟨B,upper,fun y hy => (upper y (sub hy)).antisymm ?_⟩
  obtain ⟨q,hq⟩ := subgradOn_nonempty ho hf (sub hy)
  have atY : lift (y,q) ∈ B := subset_convexHull ℝ V ⟨(y,q),⟨hy,hq⟩,rfl⟩
  have h := le_support B (innerSL ℝ (chartVector i y)) atY
  change ⟪chartVector i y,lift (y,q)⟫ ≤ chartFunction i B y at h
  simpa only [eval,sub_self,map_zero,add_zero] using h

end AFEquality.Extrusion
