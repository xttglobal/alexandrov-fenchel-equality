/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolytopalInequality
import AFEquality.FacetChart
import AFEquality.SimpleSupportFan
import AFEquality.CenteredTests
import AFEquality.PolytopeReduction

/-! The geometric induction on a common support chart, with the signed test
slot realized by shifting along a distinguished polytope. -/

noncomputable section

namespace AFEquality
namespace FacetMatrix

open Matrix Set Filter MeasureTheory
open scoped Matrix BigOperators NNReal RealInnerProductSpace Topology Pointwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {m : ℕ}

/-- Adding a positive copy of a refining body produces exactly its normal fan. -/
theorem faceRefines_positive_pencil {n : ℕ} {R K : Body n} (href : faceRefines R K)
    {t : ℝ} (ht : 0 < t) : faceRefines R (K+t • R) ∧ faceRefines (K+t • R) R := by
  refine ⟨href.add ((faceRefines.refl R).smul ht.le), ?_⟩
  intro u v he
  exact faceRefines.right K R u v ((exposedFace_pencil_eq_iff K R u v ht).1 he)

/-- Every finite family of polytopes admits simultaneous full-dimensional
approximants with identical normal fans. The reference body is centered, so
its support numbers are strictly positive even if some inputs are flat. -/
theorem common_fan_approximation {n : ℕ} (K : ι → Body n) (hp : ∀ i, IsPolytope (K i)) :
    ∃ R : Body n, IsPolytope R ∧ (0 : Space n) ∈ interior (R : Set _) ∧
      (∀ i, Filter.Tendsto (fun t : ℝ => K i+t • R) (𝓝[>] 0) (𝓝 (K i))) ∧
      ∀ i (t : ℝ), 0 < t → IsPolytope (K i+t • R) ∧
        (interior ((K i+t • R : Body n) : Set (Space n))).Nonempty ∧
        faceRefines R (K i+t • R) ∧ faceRefines (K i+t • R) R := by
  classical
  obtain ⟨Q,hQ,h0⟩ := exists_centered_polytope n
  let S := ∑ i, K i
  have hs : IsPolytope S := by
    change IsPolytope (∑ i ∈ Finset.univ, K i)
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact isPolytope_pointBody (0 : Space n)
    | insert i F hi ih => rw [Finset.sum_insert hi]; exact (hp i).add ih
  obtain ⟨z,hz⟩ := S.nonempty
  let R := (S + pointBody (-z)) + Q
  have hc : (0 : Space n) ∈ S + pointBody (-z) := ⟨z,hz,-z,rfl,add_neg_cancel z⟩
  have hR : (0 : Space n) ∈ interior (R : Set _) := by
    simpa [R] using mem_interior_body_add (S+pointBody (-z)) Q hc h0
  have hpoly : IsPolytope R := (hs.add (isPolytope_pointBody _)).add hQ
  refine ⟨R,hpoly,hR,?_,?_⟩
  · intro i
    have H : Filter.Tendsto (fun t : ℝ => K i+t • R) (𝓝 0) (𝓝 (K i+0)) :=
      ((continuous_body_add _).tendsto (K i,0)).comp
        (tendsto_const_nhds.prodMk_nhds (tendsto_smul_body_zero R))
    simpa using H.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  · intro i t ht
    have href : faceRefines R (K i) := ((faceRefines.left (S+pointBody (-z)) Q).trans
      (faceRefines.left S (pointBody (-z)))).trans (faceRefines.summand Finset.univ K (Finset.mem_univ i))
    obtain ⟨x,hx⟩ := (K i).nonempty
    have inside := mem_interior_body_add (K i) (t • R) hx (smul_body_centered R hR ht)
    exact ⟨(hp i).add (hpoly.smul t), ⟨x,by simpa using inside⟩, faceRefines_positive_pencil href ht⟩

/-- Ordinary AF for full-dimensional polytopes with the same normal fan suffices
for arbitrary convex bodies, in the same dimension. -/
theorem af_of_common_fan_polytopes {k : ℕ}
    (common : ∀ R : Body (k+2), IsPolytope R → (0 : Space (k+2)) ∈ interior (R : Set _) →
      ∀ (K L : Body (k+2)) (D : Fin k → Body (k+2)),
        (∀ P ∈ Set.range (Fin.cons K (Fin.cons L D)), IsPolytope P ∧ (interior (P : Set (Space (k+2)))).Nonempty ∧
          faceRefines R P ∧ faceRefines P R) →
        afVolume K K D * afVolume L L D ≤ afVolume K L D^2)
    (K L : Body (k+2)) (D : Fin k → Body (k+2)) :
    afVolume K K D * afVolume L L D ≤ afVolume K L D^2 := by
  apply af_of_polytopal_inequality _ K L D
  intro A B E hA hB hE
  let S : Fin (k+2) → Body (k+2) := Fin.cons A (Fin.cons B E)
  have hp (j) : IsPolytope (S j) := Fin.cases hA (fun i => Fin.cases hB hE i) j
  obtain ⟨R,hR,h0,lim,member⟩ := common_fan_approximation S hp
  let pencil := fun (P : Body (k+2)) (t : ℝ) => P+t • R
  let F := fun (t : ℝ) (i : Fin k) => pencil (E i) t
  have pair (P Q : Body (k+2)) (hP : Tendsto (pencil P) (𝓝[>] 0) (𝓝 P))
      (hQ : Tendsto (pencil Q) (𝓝[>] 0) (𝓝 Q)) :
      Tendsto (fun t => afVolume (pencil P t) (pencil Q t) (F t)) (𝓝[>] 0) (𝓝 (afVolume P Q E)) := by
    apply (continuous_mixedVolume (k+2)).continuousAt.tendsto.comp
    apply tendsto_pi_nhds.2
    intro j
    exact Fin.cases hP (fun i => Fin.cases hQ (fun z => lim z.succ.succ) i) j
  have hA' : Tendsto (pencil A) (𝓝[>] 0) (𝓝 A) := lim 0
  have hB' : Tendsto (pencil B) (𝓝[>] 0) (𝓝 B) := lim (0 : Fin (k+1)).succ
  apply le_of_tendsto_of_tendsto ((pair A A hA' hA').mul (pair B B hB' hB')) ((pair A B hA' hB').pow 2)
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
  apply common R hR h0
  rintro _ ⟨i,rfl⟩
  induction i using Fin.cases with
  | zero => exact member 0 t ht
  | succ j =>
    induction j using Fin.cases with
    | zero => exact member (0 : Fin (k+1)).succ t ht
    | succ j => exact member j.succ.succ t ht

private theorem support_subadd_normal {n : ℕ} (K : Body n) (u v : Space n) :
    AFEquality.h K (u+v) ≤ AFEquality.h K u + AFEquality.h K v := by
  apply (support_le _ _).2
  intro x hx
  change ⟪u+v,x⟫ ≤ _
  rw [inner_add_left]
  exact add_le_add (le_support K (innerSL ℝ u) hx) (le_support K (innerSL ℝ v) hx)

/-- Two exposed faces meet exactly when the support function is additive on
their two normal vectors. -/
theorem exposedFaces_meet_iff {n : ℕ} (K : Body n) (u v : Space n) :
    (exposedFace K u ∩ exposedFace K v).Nonempty ↔
      AFEquality.h K (u+v) = AFEquality.h K u + AFEquality.h K v := by
  constructor
  · rintro ⟨x,hu,hv⟩
    refine le_antisymm (support_subadd_normal K u v) ?_
    have h := le_support K (innerSL ℝ (u+v)) hu.1
    change ⟪u+v,x⟫ ≤ _ at h
    rwa [inner_add_left, hu.2, hv.2] at h
  · intro h
    obtain ⟨x,hx⟩ := exposedFace_nonempty K (u+v)
    have he := hx.2
    rw [inner_add_left, h] at he
    have hu : ⟪u,x⟫ ≤ AFEquality.h K u := le_support K (innerSL ℝ u) hx.1
    have hv : ⟪v,x⟫ ≤ AFEquality.h K v := le_support K (innerSL ℝ v) hx.1
    exact ⟨x,⟨hx.1,by linarith⟩,⟨hx.1,by linarith⟩⟩

/-- Ridge incidences of a Minkowski sum pass to its two summands, including
summands with collapsed faces. -/
theorem exposedFaces_meet_add_iff {n : ℕ} (K L : Body n) (u v : Space n) :
    (exposedFace (K+L) u ∩ exposedFace (K+L) v).Nonempty ↔
      (exposedFace K u ∩ exposedFace K v).Nonempty ∧ (exposedFace L u ∩ exposedFace L v).Nonempty := by
  simp only [exposedFaces_meet_iff, h_add]
  constructor
  · intro h
    have hK := support_subadd_normal K u v
    have hL := support_subadd_normal L u v
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hK,hL⟩
    rw [hK,hL]
    ring

/-- When two exposed faces meet, restriction of the second support inequality
to the first supporting hyperplane has an explicit right-hand side in the
orthogonal chart of the projected face. -/
theorem projectedFace_support_at_meeting_normal {n : ℕ} (K : Body (n+1)) (u : Sphere (n+1))
    (v : Space (n+1))
    (hinter : (exposedFace K u.val ∩ exposedFace K v).Nonempty) :
    AFEquality.h (projectedFace K u) (tangentCoordinates u v) = AFEquality.h K v - ⟪u.val,v⟫ * AFEquality.h K u.val := by
  let π := tangentCoordinates u
  have himage := coe_projectedFace_eq_image_tangentCoordinates K u
  have hπ := tangentCoordinates_inner u
  apply le_antisymm
  · apply (support_le _ _).2
    intro z hz
    change z ∈ ((projectedFace K u : Body n) : Set (Space n)) at hz
    rw [himage] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    change ⟪tangentCoordinates u v, tangentCoordinates u x⟫ ≤ _
    rw [hπ, hx.2]
    exact sub_le_sub_right (le_support K (innerSL ℝ v) hx.1) _
  · obtain ⟨x,hu,hv⟩ := hinter
    have hx : π x ∈ projectedFace K u := by rw [← SetLike.mem_coe, himage]; exact ⟨x,hu,rfl⟩
    have ht := le_support (projectedFace K u) (innerSL ℝ (π v)) hx
    change ⟪tangentCoordinates u v,tangentCoordinates u x⟫ ≤ _ at ht
    rwa [hπ, hu.2, hv.2] at ht

/-- The coefficient of a neighboring support number is the reciprocal length
of its tangential projection, the reciprocal sine for two unit normals. -/
theorem projectedFace_support_unit_tangent {n : ℕ} (K : Body (n+1)) (u v : Sphere (n+1))
    (hinter : (exposedFace K u.val ∩ exposedFace K v.val).Nonempty) :
    AFEquality.h (projectedFace K u) (‖tangentCoordinates u v.val‖⁻¹ • tangentCoordinates u v.val) =
      (AFEquality.h K v.val - ⟪u.val,v.val⟫ * AFEquality.h K u.val) / ‖tangentCoordinates u v.val‖ := by
  rw [h_smul_normal _ _ (inv_nonneg.mpr (norm_nonneg _)), projectedFace_support_at_meeting_normal K u v.val hinter]
  ring

/-- The squared sine in the two neighboring unit normals. -/
theorem norm_tangentCoordinates_sq {n : ℕ} (u v : Sphere (n+1)) :
    ‖tangentCoordinates u v.val‖^2 = 1 - ⟪u.val,v.val⟫^2 := by
  have hv := mem_sphere_zero_iff_norm.mp v.property
  rw [← real_inner_self_eq_norm_sq, tangentCoordinates_inner, real_inner_self_eq_norm_sq, hv]
  ring

theorem norm_tangentCoordinates_swap {n : ℕ} (u v : Sphere (n+1)) :
    ‖tangentCoordinates u v.val‖ = ‖tangentCoordinates v u.val‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_tangentCoordinates_sq, norm_tangentCoordinates_sq, real_inner_comm u.val v.val]

/-- Summing the unit-normal support functions of the projected face
produces the explicit ridge matrix acting on the ambient body's support vector.
Only positive-mass ridge incidences need to be present when the masses are nonnegative. -/
theorem ridgeMatrix_support_row {n : ℕ} (K : Body (n+1)) (u : ι → Sphere (n+1))
    (ridgeMass : Matrix ι ι ℝ) (i : ι)
    (meet : ∀ j, ridgeMass i j ≠ 0 → (exposedFace K (u i).val ∩ exposedFace K (u j).val).Nonempty) :
    (ridgeMatrix (fun i j => ridgeMass i j / ‖tangentCoordinates (u i) (u j).val‖)
      (fun i j => ⟪(u i).val,(u j).val⟫) *ᵥ (fun j => sphereSupport K (u j))) i =
      ∑ j, ridgeMass i j * AFEquality.h (projectedFace K (u i))
        (‖tangentCoordinates (u i) (u j).val‖⁻¹ • tangentCoordinates (u i) (u j).val) := by
  rw [ridgeMatrix_mulVec]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : ridgeMass i j = 0
  · simp [hj]
  · rw [projectedFace_support_unit_tangent K (u i) (u j) (meet j hj)]
    change _ * (AFEquality.h K _ - _ * AFEquality.h K _) = _
    ring

/-- Symmetry of unnormalized ridge volumes gives symmetry of the normalized edge weights. -/
theorem ridgeWeight_isSymm {n : ℕ} (u : ι → Sphere (n+1)) (ridgeMass : Matrix ι ι ℝ)
    (hs : ridgeMass.IsSymm) :
    Matrix.IsSymm (fun i j => ridgeMass i j / ‖tangentCoordinates (u i) (u j).val‖) := by
  apply IsSymm.ext
  intro i j
  rw [hs.apply i j, norm_tangentCoordinates_swap (u j) (u i)]

/-- Subtracting an arbitrary multiple of the comparison body preserves the
AF discriminant. This turns the lower-dimensional inequality for ordinary
bodies into the bound required for signed support perturbations. -/
theorem signed_facet_inequality (P H : Body (m+2)) (D : Fin m → Body (m+2)) (t : ℝ)
    (h : afVolume P P D * afVolume H H D ≤ afVolume P H D ^ 2) :
    (afVolume P P D - 2*t*afVolume P H D + t^2*afVolume H H D) * afVolume H H D ≤
      (afVolume P H D - t * afVolume H H D)^2 := by
  nlinarith only [h]

/-- On a facet support chart, the ordinary AF inequality for the
projected facet bodies in dimension `m+2` gives AF for the full facet matrix
in dimension `m+3`. The expansion and coordinate formulas record the two
geometric identities that the chart must satisfy. -/
theorem alexandrov_fenchel_of_projected_facets
    (u : ι → Sphere (m+3)) (H : Body (m+3)) (D : Fin m → Body (m+3))
    (hP : IsPolytope H) (hD : ∀ j, IsPolytope (D j))
    (lower : ∀ (S T : Body (m+2)) (F : Fin m → Body (m+2)), IsPolytope S → IsPolytope T →
      (∀ j, IsPolytope (F j)) → afVolume S S F * afVolume T T F ≤ afVolume S T F ^ 2)
    (h : ι → ℝ) (hh : ∀ i, h i = sphereSupport H (u i))
    (hzero : (0 : Space (m+3)) ∈ interior (H : Set (Space (m+3))))
    (M : Matrix ι ι ℝ) (hs : M.IsSymm) (hoff : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < M i j) i j)
    (P : (ι → ℝ) → Body (m+3)) (hpoly : ∀ v, IsPolytope (P v)) (t : (ι → ℝ) → ℝ)
    (F : ι → Fin m → Body (m+2)) (hF : ∀ i j, F i j = projectedFace (D j) (u i))
    (facetPositive : ∀ i, 0 < afVolume (projectedFace H (u i)) (projectedFace H (u i)) (F i))
    (mass : ∀ i, (M *ᵥ h) i = afVolume (projectedFace H (u i)) (projectedFace H (u i)) (F i) / (m+3 : ℝ))
    (row : ∀ v i, (M *ᵥ v) i = (afVolume (projectedFace (P v) (u i)) (projectedFace H (u i)) (F i) -
      t v * afVolume (projectedFace H (u i)) (projectedFace H (u i)) (F i)) / (m+3 : ℝ))
    (decomp : ∀ v, v ⬝ᵥ (M *ᵥ v) = ∑ i, h i *
      ((afVolume (projectedFace (P v) (u i)) (projectedFace (P v) (u i)) (F i) -
        2*t v*afVolume (projectedFace (P v) (u i)) (projectedFace H (u i)) (F i) +
        (t v)^2*afVolume (projectedFace H (u i)) (projectedFace H (u i)) (F i)) / (m+3 : ℝ)))
    (x y : ι → ℝ) (hy : 0 ≤ y ⬝ᵥ (M *ᵥ y)) :
    (x ⬝ᵥ (M *ᵥ x)) * (y ⬝ᵥ (M *ᵥ y)) ≤ (x ⬝ᵥ (M *ᵥ y))^2 := by
  have hn : 0 < (m+3 : ℝ) := by positivity
  have hpos (i) : 0 < h i := by
    rw [hh i]
    apply support_pos_of_zero_mem_interior hzero
    intro hi
    have hnorm := mem_sphere_zero_iff_norm.mp (u i).property
    simp [hi] at hnorm
  apply alexandrov_fenchel_of_facet_induction hs hoff hconn h hpos
    (fun i => mass i ▸ div_pos (facetPositive i) hn) _ decomp _ x y hy
  intro v i
  rw [mass, row, div_pow]
  rw [div_mul_div_comm, ← sq]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply signed_facet_inequality
  apply lower _ _ _ (projectedFace_isPolytope (hpoly _) _) (projectedFace_isPolytope hP _)
  intro j
  rw [hF]
  exact projectedFace_isPolytope (hD j) _

end FacetMatrix
end AFEquality
