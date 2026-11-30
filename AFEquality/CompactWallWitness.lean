/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallWitnessExclusion
import AFEquality.CompactWallAffinity
import AFEquality.WallLeafIsometry

/-! Final exclusion of a compact kink wall, in an arbitrary ambient frame. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Extrusion Extrusion.WallLeaf Extrusion.MixedChartWindow

/-- The linear part of the affine inclusion of the wall into the ambient chart. -/
def wallTangent (e : Space 3 ≃ᵃⁱ[ℝ] Space 3) : Space 2 →ₗ[ℝ] Space 3 :=
  e.linearIsometryEquiv.toLinearEquiv.toLinearMap.comp plane

theorem plane_as_tangent (e : Space 3 ≃ᵃⁱ[ℝ] Space 3) (y : Space 2) :
    e 0 + wallTangent e y = e (plane y) := by
  have h := e.map_vadd 0 (plane y)
  simpa [wallTangent,vadd_eq_add,add_comm] using h.symm

/-- The planar entry is the canonical restriction of the third ambient
convex function. Compactness and zero divergence thus exclude the original
ambient wall at every relative-interior point, including translated walls. -/
theorem exclude_compact_cut_wall (W : MixedChartWindow 3) (e : Space 3 ≃ᵃⁱ[ℝ] Space 3)
    (f g : W.Entry) (hit : (plane ⁻¹' (frameWindow W e).region).Nonempty)
    (i : Fin 3) {K D : Set (Space 2)} (ho : IsOpen D) (hc : IsCompact K) (cv : Convex ℝ K)
    (inside : K ⊆ D) (region : K ⊆ interior (sectionWindow (frameWindow W e) hit).region)
    {z : Space 2} (hz : z ∈ interior K)
    (frame : LinearMap.range (wallTangent e) ≤
      Submodule.span ℝ (flatDirectionsOn W.domain g.val (e (plane z))))
    (no : ∀ d ∈ flatDirectionsOn W.domain g.val (e (plane z)),
      d ∈ flatDirectionsOn W.domain f.val (e (plane z)) → d = 0)
    (div : ColumnDivergenceFree D (cutTensor (fun v w =>
      (sectionWindow (frameWindow W e) hit).mixedHessianTensor i
        (fun _ : Fin 1 => sectionEntry (frameWindow W e) hit (frameEntry W e f)) v w) K)) : False := by
  let V := sectionWindow (frameWindow W e) hit
  let U := sectionEntry (frameWindow W e) hit (frameEntry W e f)
  obtain ⟨p,b,aff⟩ := WallStress.compact_wall_affine V i U ho hc cv ⟨z,hz⟩ inside region div
  refine exclude_affine_wall (f := f.val) (g := g.val) W.isOpen hz (e 0) (wallTangent e)
    (e.linearIsometryEquiv.injective.comp plane_embedding.injective) ?_ g.property ?_ ?_ p b ?_
  · intro y hy
    rw [plane_as_tangent]
    exact V.subset (interior_subset (region hy))
  · rwa [plane_as_tangent]
  · rwa [plane_as_tangent]
  · intro y hy
    rw [plane_as_tangent]
    exact aff y hy

end AFEquality.Parabolic
