/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PlaneBlockGluing
import AFEquality.OneSlotExtension
import AFEquality.IntrinsicDecomposition

/-! The critical equality case in dimension three when the reference is planar. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory FacetMatrix FacetMatrix.SimpleFacetChart
open scoped RealInnerProductSpace
variable {n k : ℕ}

theorem isPolytope_linearImage {m : ℕ} (L : Space n →ₗ[ℝ] Space m) {K : Body n} (poly : IsPolytope K) :
    IsPolytope (linearImage L K) := by
  obtain ⟨F,finite,eq⟩ := poly
  exact ⟨L '' F,finite.image _,by change L '' (K : Set (Space n)) = _; rw [eq,L.image_convexHull]⟩

private theorem planar_nonneg_proportional (X Y H : Body 2) (D : Fin 0 → Body 2) (a : ℝ) (ha : 0 ≤ a)
    (val : ∀ T, afVolume T X D-afVolume T Y D = a * afVolume T H D) :
    ∃ s : Space 2, ∀ z : Space 2, h X z - h Y z = a*h H z + ⟪z,s⟫ := by
  obtain ⟨s,eq⟩ := planar_translate_of_equal_pairings X (Y+a • H) D (fun T => by
    rw [afVolume_comm T (Y+a • H),afVolume_perturb (mixedAreaMeasure_represents _) Y H ha,
      afVolume_comm Y T,afVolume_comm H T]
    linarith only [val T])
  refine ⟨s,fun z => ?_⟩
  rw [eq,h_add,h_add,h_point,h_smul ha]
  ring

theorem planar_proportional_support (X Y H : Body 2) (D : Fin 0 → Body 2) (a : ℝ)
    (val : ∀ T, afVolume T X D-afVolume T Y D = a * afVolume T H D) :
    ∃ s : Space 2, ∀ z : Space 2, h X z - h Y z = a*h H z + ⟪z,s⟫ := by
  rcases le_total 0 a with pos|neg
  · exact planar_nonneg_proportional X Y H D a pos val
  · obtain ⟨s,eq⟩ := planar_nonneg_proportional Y X H D (-a) (neg_nonneg.mpr neg)
      (fun T => by rw [neg_mul,← val T,neg_sub])
    exact ⟨-s,fun z => by rw [inner_neg_right]; linarith [eq z]⟩

private theorem h_tangent_projection (P : Body (n+1)) (u : Sphere (n+1)) (x : Space (n+1))
    (perp : ⟪u.val,x⟫ = 0) : h (linearImage (tangentCoordinates u) P) (tangentCoordinates u x) = h P x := by
  change sSup ((innerSL ℝ (tangentCoordinates u x)) '' ((tangentCoordinates u) '' (P : Set _))) = _
  rw [image_image]
  apply congrArg sSup (image_congr fun y _ => ?_)
  change ⟪tangentCoordinates u x,tangentCoordinates u y⟫ = ⟪x,y⟫
  rw [tangentCoordinates_inner,perp,zero_mul,sub_zero]

private theorem lift_tangent_linear (u : Sphere (n+1)) (s : Space n) (x : Space (n+1)) :
    ⟪tangentCoordinates u x,s⟫ = ⟪x,liftTangent u s⟫ := by
  rw [real_inner_comm s (tangentCoordinates u x),real_inner_comm (liftTangent u s) x,← (rotateNormal u).inner_map_map (liftTangent u s) x]
  change _ = ⟪rotateNormal u ((rotateNormal u).symm (Extrusion.insertZero 0 s)),rotateNormal u x⟫
  rw [LinearIsometryEquiv.apply_symm_apply,Extrusion.inner_insertZero]
  rfl

theorem intrinsic_balance_of_supported_null (C : Fin k → Body (k+2)) (hc : CriticalCollection C)
    (I : Finset (Fin k)) (d : collectionRank C I = I.card+1) (X Y : Body (k+2)) (M N : Body (I.card+1))
    (v : Space (k+2)) (null : afVolume X (ballBody _) C = afVolume Y (ballBody _) C)
    (val : ∀ z ∈ (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support,
      h X z.val-h Y z.val = ⟪z.val,v⟫ + (h (includeBody (collectionSpan C I) d M) z.val -
        h (includeBody (collectionSpan C I) d N) z.val)) :
    let A := orthogonalBody (collectionSpan C I) d ∘ C ∘ I.orderEmbOfFin rfl
    mixedVolume (Fin.cons M A) = mixedVolume (Fin.cons N A) := by
  let S := collectionSpan C I
  let inc := includeBody S d
  let B := ballBody (k+2)
  let μ := (mixedAreaMeasure (Fin.cons B C)).toMeasure
  let area := mixedAreaMeasure_represents (Fin.cons B C)
  have int (P : Body (k+2)) : Integrable (sphereSupport P) μ :=
    (sphereSupport P).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have test := integral_congr_ae (μ:=μ) (Filter.mem_of_superset Measure.support_mem_ae
    (fun z hz => show sphereSupport X z-sphereSupport Y z = sphereSupport (pointBody v) z +
      (sphereSupport (inc M) z-sphereSupport (inc N) z) by rw [show sphereSupport (pointBody v) z = _ from h_point v z.val]; exact val z hz))
  have diff : Integrable (fun z : Sphere (k+2) => sphereSupport (inc M) z - sphereSupport (inc N) z) μ :=
    (int (inc M)).sub (int (inc N))
  rw [integral_sub (int X) (int Y),integral_add (int (pointBody v)) diff,
    integral_sub (int (inc M)) (int (inc N)),area.2,area.2,area.2,area.2,area.2] at test
  change _ * afVolume X B C - _ * afVolume Y B C = _ * afVolume (pointBody v) B C +
    (_ * afVolume (inc M) B C - _ * afVolume (inc N) B C) at test
  have zero : afVolume (pointBody v) B C = 0 := mixedVolume_point (i:=0) (v:=v) (Fin.cons_zero ..)
  rw [null,sub_self,zero,mul_zero,zero_add,← mul_sub] at test
  have same := sub_eq_zero.mp ((mul_eq_zero.mp test.symm).resolve_left (by positivity))
  have p := afVolume_intrinsic_test C I d M B
  have q := afVolume_intrinsic_test C I d N B
  have h := critical_block_nondegeneracy C I hc d
  dsimp only at p q h ⊢
  change afVolume (includeBody (collectionSpan C I) d M) B C = afVolume (includeBody (collectionSpan C I) d N) B C at same
  rw [same] at p
  exact mul_right_cancel₀ h.1.ne' (p.symm.trans q)

/-- For a critical planar polygon in three dimensions, equality of the
ambient free-slot mixed measures is linear plus one balanced intrinsic
planar summand on the whole ball support. -/
theorem three_planar_block_null (C : Fin 1 → Body 3) (hc : CriticalCollection C)
    (pC : ∀ j, IsPolytope (C j)) (rank : collectionRank C Finset.univ = (Finset.univ : Finset (Fin 1)).card+1)
    (P Q : Body 3) (null : (mixedAreaMeasure (Fin.cons P C)).toMeasure = (mixedAreaMeasure (Fin.cons Q C)).toMeasure) :
    let I := (Finset.univ : Finset (Fin 1))
    let S := collectionSpan C I
    let A := orthogonalBody S rank ∘ C ∘ I.orderEmbOfFin rfl
    ∃ (v : Space 3) (M N : Body (I.card+1)), IsPolytope M ∧ IsPolytope N ∧
      mixedVolume (Fin.cons M A) = mixedVolume (Fin.cons N A) ∧
      ∀ z ∈ (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support,
        h P z.val - h Q z.val = ⟪z.val,v⟫ +
          (h (includeBody S rank M) z.val - h (includeBody S rank N) z.val) := by
  let I := (Finset.univ : Finset (Fin 1))
  let S := collectionSpan C I
  let H := C 0
  let D := Fin.tail C
  have cons : Fin.cons H D = C := Fin.cons_self_tail C
  have crit : CriticalCollection (Fin.cons H D) := cons ▸ hc
  have pair := (area_eq_iff_pairings P Q C).mp null
  obtain ⟨X,Y,hX,hY,zero,on,dom⟩ := polytopal_one_slot_extension H D (pC 0) (fun j => j.elim0) crit P Q
    (cons ▸ pair)
  have aff : (affineSpan ℝ (H : Set (Space 3))).direction = S := by
    have e : I = {0} := by ext j; simp [I,Subsingleton.elim j (0 : Fin 1)]
    change _ = collectionSpan C I
    rw [e,collectionSpan,Finset.sup_singleton]
  have dim : 2 ≤ Module.finrank ℝ S := by change 2 ≤ collectionRank C Finset.univ; rw [rank]; simp
  obtain ⟨v,eq⟩ := glue_full_block_slices S dim rank X Y H aff.le (fun u hu => by
    obtain ⟨a,val⟩ := critical_projected_proportional H X Y D crit zero dom u (aff ▸ hu)
    obtain ⟨s,id⟩ := planar_proportional_support _ _ _ _ a val
    refine ⟨a,liftTangent u s,fun z perp => ?_⟩
    have hz := id (tangentCoordinates u z)
    rw [h_tangent_projection _ _ _ perp,h_tangent_projection _ _ _ perp,h_tangent_projection _ _ _ perp,
      lift_tangent_linear] at hz
    exact hz)
  rw [cons] at on zero
  let M := orthogonalBody S rank X
  let N := orthogonalBody S rank Y
  refine ⟨v,M,N,isPolytope_linearImage _ hX,isPolytope_linearImage _ hY,intrinsic_balance_of_supported_null C hc I rank X Y M N v
    (by rw [afVolume_comm X,afVolume_comm Y]; exact zero _) (fun z _ => eq z.val),fun z hz => ?_⟩
  exact (on hz).symm.trans (eq z.val)

end AFEquality.SubspaceProduct
