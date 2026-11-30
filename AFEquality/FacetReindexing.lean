/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FacetWeightsAll
import AFEquality.FacetNormals
import AFEquality.CenteredTests

noncomputable section
namespace AFEquality.FacetMatrix
open Set
open scoped Pointwise RealInnerProductSpace
variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Express the mixed area formula on the fixed normal list of a common simple
refinement. All nonzero lower mixed volumes occur in this one chart, including
for tuples containing flat test bodies. -/
theorem mixedVolume_on_support_chart (K : Body (m+2)) (u : ι → Sphere (m+2)) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion (fun i => (u i).val) b)
    (h0 : (0 : Space (m+2)) ∈ interior (K : Set _)) (hu : Function.Injective u)
    (simple : ∀ x ∈ (K : Set (Space (m+2))).extremePoints ℝ,
      Function.Injective (fun y : Space (m+2) => fun i : activeSet (fun i => (u i).val) b x => ⟪(u i).val,y⟫))
    (C : Fin (m+1) → Body (m+2)) (hc : ∀ i, IsPolytope (C i)) (href : ∀ i, faceRefines K (C i))
    (P : Body (m+2)) :
    ∑ i, h P (u i).val * mixedVolume (fun j => projectedFace (C j) (u i)) =
      ((m+2 : ℕ) : ℝ) * mixedVolume (Fin.cons P C) := by
  classical
  let W := fun v : Sphere (m+2) => mixedVolume (fun j => projectedFace (C j) v)
  let f := fun v : Sphere (m+2) => h P v.val * W v
  let S := ∑ j, C j
  obtain ⟨x,hx⟩ := S.nonempty
  let B := K + (S + pointBody (-x))
  have cen : (0 : Space (m+2)) ∈ interior (B : Set _) := by
    have hS : (0 : Space (m+2)) ∈ S + pointBody (-x) := ⟨x,hx,-x,rfl,add_neg_cancel _⟩
    simpa [B,add_comm K] using mem_interior_body_add (S + pointBody (-x)) K hS h0
  have refB : faceRefines K B := (faceRefines.refl K).add
    ((faceRefines.sum Finset.univ C (fun j _ => href j)).add (faceRefines_pointBody K (-x)))
  have capture (v : Sphere (m+2)) (hv : W v ≠ 0) : v ∈ Finset.univ.image u := by
    have pos : exposedFaceArea B v ≠ 0 := by
      intro hz
      apply hv
      apply mixedVolume_eq_zero_of_sum_null
      have hle := bodyVolume_le_add (projectedFace S v) (projectedFace (K+pointBody (-x)) v)
      have eq : S+(K+pointBody (-x)) = B := by dsimp only [B]; abel
      rw [← projectedFace_add,eq,projectedFace_volume B v,hz] at hle
      change bodyVolume (∑ j, projectedFace (C j) v) = 0
      rw [← projectedFace_sum]
      exact hle.antisymm ENNReal.toReal_nonneg
    obtain ⟨j,hj,_⟩ := positive_facet_normal_in_range B u _ (supportRegion_of_coarser_fan K B _ b he simple refB) cen v pos
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩
  obtain ⟨U,_,support,formula⟩ := polytopal_face_weights_all_tests C hc
  change ∑ i, f (u i) = _
  rw [← Finset.sum_image (f := f) (s := Finset.univ) (g := u) (fun _ _ _ _ h => hu h)]
  exact (sum_eq_of_common_support _ _ f
    (fun v hv => capture v (fun hw => hv (by simp [f,hw]))) (fun v hv => support v (fun hw => hv (by simp [f,W,hw])))).trans (formula P)

end AFEquality.FacetMatrix
