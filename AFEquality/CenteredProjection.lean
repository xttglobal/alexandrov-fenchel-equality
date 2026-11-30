/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ProjectedNullity

noncomputable section
namespace AFEquality
open Set FacetMatrix FacetMatrix.SimpleFacetChart
open scoped Pointwise
variable {m n : ℕ}

private theorem translate_image (H : Body n) (a : Space n) :
    AffineEquiv.vaddConst ℝ a '' (H : Set (Space n)) = (H+pointBody a : Body n) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y,hy,a,rfl,rfl⟩
  · rintro ⟨y,hy,p,(rfl : p = a),rfl⟩
    exact ⟨y,hy,rfl⟩

private theorem direction_translate (H : Body n) (a : Space n) :
    (affineSpan ℝ ((H+pointBody a : Body n) : Set (Space n))).direction =
      (affineSpan ℝ (H : Set (Space n))).direction := by
  let φ := AffineEquiv.vaddConst ℝ a
  rw [← translate_image,direction_affineSpan,direction_affineSpan]
  exact φ.toAffineMap.map_vectorSpan.symm.trans (Submodule.map_id _)

theorem projected_signed_square_zero (H X Y : Body (m+3)) (D : Fin m → Body (m+3))
    (null : ∀ T, afVolume T X (Fin.cons H D) = afVolume T Y (Fin.cons H D))
    (dom : quadraticArea D X X + quadraticArea D Y Y ≤ quadraticArea D X Y + quadraticArea D X Y)
    (u : Sphere (m+3)) (hu : u.val ∈ (affineSpan ℝ (H : Set (Space (m+3)))).direction) :
    let π := linearImage (tangentCoordinates u)
    let E := fun j => π (D j)
    afVolume (π X) (π X) E - 2*afVolume (π X) (π Y) E + afVolume (π Y) (π Y) E = 0 := by
  obtain ⟨a,ha⟩ := H.nonempty.intrinsicInterior H.convex
  let K := H+pointBody (-a)
  have center : (0 : Space (m+3)) ∈ intrinsicInterior ℝ (K : Set (Space (m+3))) := by
    rw [show (K : Set (Space (m+3))) = _ from (translate_image H (-a)).symm,
      AffineEquiv.intrinsicInterior_image]
    exact ⟨a,ha,add_neg_cancel a⟩
  have dir := direction_translate H (-a)
  have unchanged (T Z : Body (m+3)) : afVolume T Z (Fin.cons K D) = afVolume T Z (Fin.cons H D) := by
    rw [swap_first_third T Z K,swap_first_third T Z H]
    exact afVolume_translate H Z (Fin.cons T D) (-a)
  exact projected_square_zero_of_nonpositive_area K X Y D center
    (fun T => (unchanged T X).trans ((null T).trans (unchanged T Y).symm)) dom u (dir ▸ hu)

theorem projected_area_null (H X Y : Body (m+3)) (D : Fin m → Body (m+3))
    (sc : SupercriticalCollection (Fin.cons H D))
    (null : ∀ T, afVolume T X (Fin.cons H D) = afVolume T Y (Fin.cons H D))
    (dom : quadraticArea D X X + quadraticArea D Y Y ≤ quadraticArea D X Y + quadraticArea D X Y)
    (u : Sphere (m+3)) (hu : u.val ∈ (affineSpan ℝ (H : Set (Space (m+3)))).direction) :
    let π := linearImage (tangentCoordinates u)
    (mixedAreaMeasure (Fin.cons (π X) (fun j => π (D j)))).toMeasure =
      (mixedAreaMeasure (Fin.cons (π Y) (fun j => π (D j)))).toMeasure := by
  let π := linearImage (tangentCoordinates u)
  exact (primitive_signed_form_and_kernel _ (π X) (π Y) (π H) (sc.positive_projected_comparison u)
    (primitive_on_every_projection H X Y D null u)).2.mp (projected_signed_square_zero H X Y D null dom u hu)

end AFEquality
