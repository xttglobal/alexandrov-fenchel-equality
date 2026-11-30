/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PrescribedFacetNormals
import AFEquality.PolytopalRigidity
import AFEquality.CriticalBlockTests
import AFEquality.PolytopeSupport
import AFEquality.HomogeneousAtoms

/-! Finite intrinsic directions of a critical polytopal block and
interpolation by support-function differences. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory FacetMatrix FacetMatrix.SimpleFacetChart
open scoped Pointwise
variable {m n k : ℕ}

theorem interpolate_finite_support_values (F : Finset (Sphere (n+1))) (v : Sphere (n+1) → ℝ) :
    ∃ P Q : Body (n+1), IsPolytope P ∧ IsPolytope Q ∧
      ∀ u ∈ F, sphereSupport P u-sphereSupport Q u = v u := by
  classical
  obtain ⟨ι,ft,de,A,contains⟩ := exists_chart_with_normals F
  letI := ft
  letI := de
  obtain ⟨P,t,ht,pP,_,_,val⟩ := signed_support_realization A.body
    (fun i => (A.normal i).val) (A.heights A.body) A.height_pos A.present A.poly A.simple (v ∘ A.normal)
  refine ⟨P,t • A.body,pP,A.poly.smul t,?_⟩
  intro u hu
  obtain ⟨i,rfl⟩ := contains u hu
  change h P (A.normal i).val-h (t • A.body) (A.normal i).val = _
  rw [val i rfl,h_smul ht.le]
  change v (A.normal i)+t*A.heights A.body i-t*A.heights A.body i = _
  ring

theorem finite_polytopal_area_support (C : Fin (m+1) → Body (m+2)) (p : ∀ j, IsPolytope (C j)) :
    (mixedAreaMeasure C).toMeasure.support.Finite := by
  obtain ⟨F,nn,supported,form⟩ := polytopal_face_weights_all_tests C p
  obtain ⟨μ,area,supp⟩ := polytopal_area_support C p
  rw [(mixedAreaMeasure_represents _).unique area,supp]
  exact F.finite_toSet.subset (fun x hx => supported x hx.ne')

namespace SubspaceProduct

/-- If the intrinsic support of a critical block is finite, then the
nonzero projection of each ambient support ray points to an
intrinsic support direction. This includes every polytopal critical block. -/
theorem projected_support_in_block (C : Fin k → Body (k+2)) (I : Finset (Fin k))
    (d : collectionRank C I = I.card+1) (X : Body (k+2))
    (finite : (mixedAreaMeasure (orthogonalBody (collectionSpan C I) d ∘ C ∘ I.orderEmbOfFin rfl)).toMeasure.support.Finite)
    (u : Sphere (k+2)) (hu : u ∈ (mixedAreaMeasure (Fin.cons X C)).toMeasure.support)
    (ne : orthogonalCoordinates (collectionSpan C I) d u.val ≠ 0) :
    unitDirection (orthogonalCoordinates (collectionSpan C I) d u.val) ne ∈
      (mixedAreaMeasure (orthogonalBody (collectionSpan C I) d ∘ C ∘ I.orderEmbOfFin rfl)).toMeasure.support := by
  classical
  let S := collectionSpan C I
  let y := orthogonalCoordinates S d u.val
  let z := unitDirection y ne
  let A := orthogonalBody S d ∘ C ∘ I.orderEmbOfFin rfl
  let κ := (mixedAreaMeasure A).toMeasure
  change z ∈ κ.support
  by_contra out
  let F := finite.toFinset
  obtain ⟨M,N,_,_,val⟩ := interpolate_finite_support_values (insert z F) (fun w => if w=z then 1 else 0)
  have agree : EqOn (sphereSupport M) (sphereSupport N) κ.support := by
    intro w hw
    have inF : w ∈ F := finite.mem_toFinset.mpr hw
    have eq := val w (Finset.mem_insert_of_mem inF)
    have neW : w ≠ z := fun h => out (h ▸ hw)
    exact sub_eq_zero.mp (by simpa only [if_neg neW] using eq)
  have eq := support_agreement_of_intrinsic C I d M N X agree hu
  change h (includeBody S d M) u.val = h (includeBody S d N) u.val at eq
  rw [h_includeBody,h_includeBody] at eq
  have norm (P : Body (I.card+1)) : h P y = ‖y‖*sphereSupport P z :=
    (congrArg (h P) (NormedSpace.norm_smul_normalize y).symm).trans (h_smul_normal P _ (norm_nonneg y))
  change h M y = h N y at eq
  rw [norm M,norm N] at eq
  have atZ := mul_left_cancel₀ (norm_ne_zero_iff.mpr ne) eq
  have diff := val z (Finset.mem_insert_self _ _)
  simp [atZ] at diff

/-- Every abstract assignment on the finitely many intrinsic support rays
with weighted mean zero is realized by a balanced polytopal block pair. -/
theorem interpolate_balanced_block (A : Fin n → Body (n+1)) (F : Finset (Sphere (n+1)))
    (κ : Measure (Sphere (n+1))) (area : IsMixedAreaMeasure A κ) (cover : κ.support ⊆ F)
    (f : Sphere (n+1) → ℝ) (bal : ∫ z, f z ∂κ = 0) :
    ∃ M N : Body (n+1), IsPolytope M ∧ IsPolytope N ∧
      mixedVolume (Fin.cons M A) = mixedVolume (Fin.cons N A) ∧
      ∀ z ∈ F, sphereSupport M z-sphereSupport N z = f z := by
  obtain ⟨M,N,pM,pN,val⟩ := interpolate_finite_support_values F f
  letI := area.1
  have int (K : Body (n+1)) : Integrable (sphereSupport K) κ :=
    (sphereSupport K).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eq : (∫ z, sphereSupport M z - sphereSupport N z ∂κ) = ∫ z, f z ∂κ :=
    integral_congr_ae (Filter.mem_of_superset Measure.support_mem_ae (fun z hz => val z (cover hz)))
  rw [integral_sub (int M) (int N),area.2,area.2,bal,← mul_sub] at eq
  exact ⟨M,N,pM,pN,sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by positivity)),val⟩

end SubspaceProduct
end AFEquality
