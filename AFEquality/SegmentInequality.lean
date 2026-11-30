/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PlanarInequality
import AFEquality.Isometries
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! The ordinary AF inequality in every dimension when the reference bodies are segments. -/

noncomputable section
namespace AFEquality

open Set
open scoped Pointwise NNReal

/-- A closed segment, including a singleton when its endpoints coincide. -/
def segmentBody {n : ℕ} (a b : Space n) : Body n :=
  ⟨segment ℝ a b, convex_segment a b, by
    rw [segment_eq_image ℝ]; exact isCompact_Icc.image (by fun_prop),
    ⟨a,left_mem_segment ..⟩⟩

private theorem segmentBody_translate {n : ℕ} (a b : Space n) :
    segmentBody a b = segmentBody 0 (b-a) + pointBody a := by
  apply SetLike.coe_injective
  change segment ℝ a b = segment ℝ 0 (b-a) + {a}
  rw [add_comm, Set.singleton_add]
  change segment ℝ a b = a +ᵥ segment ℝ (0 : Space n) (b-a)
  rw [vadd_segment]
  simp only [vadd_eq_add, add_zero, add_sub_cancel]

private theorem rotate_segment {n : ℕ} (R : Space n ≃ₗᵢ[ℝ] Space n) (a b : Space n) :
    Orthogonal.body R (segmentBody a b) = segmentBody (R a) (R b) :=
  SetLike.coe_injective (image_segment ℝ R.toLinearEquiv.toAffineEquiv.toAffineMap a b)

private theorem project_segment {n : ℕ} (i : Fin (n+1)) (a b : Space (n+1)) :
    Extrusion.project i (segmentBody a b) = segmentBody (Extrusion.dropCoordinate i a) (Extrusion.dropCoordinate i b) :=
  SetLike.coe_injective (image_segment ℝ (Extrusion.dropCoordinate i).toAffineMap a b)

private theorem segmentBody_axis {n : ℕ} (i : Fin (n+1)) (r : ℝ≥0) :
    segmentBody 0 ((r:ℝ) • EuclideanSpace.single i (1 : ℝ)) = Extrusion.axisSegment i r := by
  apply SetLike.coe_injective
  let A := LinearMap.toSpanSingleton ℝ _ (EuclideanSpace.single i (1 : ℝ))
  change segment ℝ 0 ((r:ℝ) • EuclideanSpace.single i 1) = A '' Icc 0 (r:ℝ)
  rw [← (segment_eq_Icc (show (0:ℝ) ≤ r by exact r.2))]
  exact (by simpa [A] using (image_segment ℝ A.toAffineMap 0 (r:ℝ)).symm)

private theorem afVolume_rotate {m : ℕ} (R : Space (m+2) ≃ₗᵢ[ℝ] Space (m+2))
    (K L : Body (m+2)) (D : Fin m → Body (m+2)) :
    afVolume (Orthogonal.body R K) (Orthogonal.body R L) (Orthogonal.body R ∘ D) = afVolume K L D := by
  simpa only [Fin.comp_cons, afVolume] using Orthogonal.mixedVolume_body R (Fin.cons K (Fin.cons L D))

private theorem afVolume_translate_reference {m : ℕ} (K L S : Body (m+3)) (a : Space (m+3)) (D : Fin m → Body (m+3)) :
    afVolume K L (Fin.cons (S+pointBody a) D) = afVolume K L (Fin.cons S D) := by
  unfold afVolume mixedVolume
  simp only [List.ofFn_cons]
  have e := congrArg (fun f : Body (m+3) → ℝ => fwdDiff K (fwdDiff L f) 0 / ((m+3).factorial:ℝ))
    (differences_translate_slot S (List.ofFn D) a)
  exact e

/-- Arbitrary closed segment reference bodies give AF for any two compact
convex comparison bodies. No independence of the segment directions is required. -/
theorem alexandrov_fenchel_segment_references (m : ℕ) :
    ∀ (K L : Body (m+2)) (a b : Fin m → Space (m+2)),
      afVolume K K (fun i => segmentBody (a i) (b i)) * afVolume L L (fun i => segmentBody (a i) (b i)) ≤
      afVolume K L (fun i => segmentBody (a i) (b i)) ^ 2 := by
  induction m with
  | zero => intro K L a b; exact Planar.alexandrov_fenchel ..
  | succ m ih =>
    intro K L a b
    let v := b 0-a 0
    let c : Fin (m+3) := 0
    let e := (‖v‖₊:ℝ) • EuclideanSpace.single c (1:ℝ)
    let R : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3) := Submodule.reflection (ℝ ∙ (v-e))ᗮ
    have hR : R v = e := by apply Submodule.reflection_sub; simp [e, norm_smul, EuclideanSpace.single, PiLp.norm_single]
    let D := fun j : Fin m => segmentBody (R (a j.succ)) (R (b j.succ))
    let S := fun j : Fin (m+1) => segmentBody (a j) (b j)
    have heq : Orthogonal.body R ∘ S = Fin.cons (Extrusion.axisSegment c ‖v‖₊ + pointBody (R (a 0))) D := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j
      · change Orthogonal.body R (segmentBody _ _) = _
        rw [rotate_segment, segmentBody_translate, ← map_sub, hR, segmentBody_axis]
        rfl
      · exact rotate_segment R _ _
    have nd := ih (Extrusion.project c (Orthogonal.body R K)) (Extrusion.project c (Orthogonal.body R L))
      (fun j : Fin m => Extrusion.dropCoordinate c (R (a j.succ)))
      (fun j : Fin m => Extrusion.dropCoordinate c (R (b j.succ)))
    have hD : Extrusion.project c ∘ D = fun j => segmentBody (Extrusion.dropCoordinate c (R (a j.succ)))
        (Extrusion.dropCoordinate c (R (b j.succ))) := funext fun j => project_segment c _ _
    rw [← hD] at nd
    have upper := Extrusion.alexandrov_fenchel_axisSegment_reference c ‖v‖₊ (Orthogonal.body R K) (Orthogonal.body R L) D nd
    change afVolume K K S * afVolume L L S ≤ afVolume K L S ^ 2
    rw [← afVolume_rotate R K K S, ← afVolume_rotate R L L S, ← afVolume_rotate R K L S, heq]
    simpa only [afVolume_translate_reference] using upper

end AFEquality
