/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FrozenTraceInterpolation
import AFEquality.BlockTraceTransfer
import AFEquality.ThreeDimensionalBlock

/-! The finite-dimensional space of frozen traces. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {k : ℕ} {C : Fin k → Body (k+2)}

abbrev BlockIndex.directions (I : BlockIndex C) :=
  (mixedAreaMeasure I.references).toMeasure.support

/-- One finite interpolation space in the coordinates of each maximal block. -/
structure FrozenInterpolation (C : Fin k → Body (k+2)) where
  piece (I : BlockIndex C) : Submodule ℝ (differenceSpace (I.val.card+1))
  finite (I) : FiniteDimensional ℝ (piece I)
  translations (I) : LinearMap.range (translationDifference _) ≤ piece I
  bijective (I) : Function.Bijective ((intrinsicRestriction I.directions).domRestrict (piece I))

private theorem finite_block_directions {d : ℕ} (hd : 0 < d) (A : Fin d → Body (d+1))
    (pol : ∀ j, IsPolytope (A j)) : (mixedAreaMeasure A).toMeasure.support.Finite := by
  cases d with
  | zero => omega
  | succ d => exact finite_polytopal_area_support A pol

def FrozenInterpolation.ofPolytopalBlocks (C : Fin k → Body (k+2)) (hc : CriticalCollection C)
    (pol : ∀ (I : BlockIndex C) j, j ∈ I.val → IsPolytope (C j)) : FrozenInterpolation C := by
  have fin (I : BlockIndex C) : I.directions.Finite :=
    finite_block_directions (Finset.card_pos.mpr I.property.1) I.references
      (fun j => isPolytope_linearImage _ (pol I _ (I.val.orderEmbOfFin_mem rfl j)))
  choose S fd tr res using fun I : BlockIndex C => exists_intrinsic_interpolation I.directions (fin I)
    (critical_block_nondegeneracy C I.val hc I.property.2.1).2
  exact ⟨S,fd,tr,res⟩

namespace FrozenInterpolation

variable (F : FrozenInterpolation C)

/-- The balanced part of the chosen interpolation space. -/
def balanced (I : BlockIndex C) : Submodule ℝ (differenceSpace (I.val.card+1)) :=
  F.piece I ⊓ ((sphereIntegralMap (mixedAreaMeasure I.references)).comp (differenceSpace _).subtype).ker

theorem finite_balanced (I : BlockIndex C) : FiniteDimensional ℝ (F.balanced I) := by
  letI : FiniteDimensional ℝ (F.piece I) := F.finite I
  exact Submodule.finiteDimensional_of_le (show F.balanced I ≤ F.piece I from inf_le_left)

def liftPiece (I : BlockIndex C) : F.balanced I →ₗ[ℝ] differenceSpace (k+2) :=
  (intrinsicLift (collectionSpan C I.val) I.property.2.1).comp (F.balanced I).subtype

abbrev Parameters := Space (k+2) × ((I : BlockIndex C) → F.balanced I)

/-- Add the translation and the homogeneous lifts of all the chosen balanced pieces. -/
def assemble : F.Parameters →ₗ[ℝ] differenceSpace (k+2) :=
  (translationDifference _).coprod (∑ I, (F.liftPiece I).comp (LinearMap.proj I))

def space : Submodule ℝ C(Sphere (k+2),ℝ) :=
  LinearMap.range ((differenceSpace _).subtype.comp F.assemble)

theorem finite_space : FiniteDimensional ℝ F.space := by
  letI (I : BlockIndex C) : FiniteDimensional ℝ (F.balanced I) := F.finite_balanced I
  letI : FiniteDimensional ℝ ((I : BlockIndex C) → F.balanced I) :=
    FiniteDimensional.finiteDimensional_pi' _ _
  letI : FiniteDimensional ℝ F.Parameters := Module.Finite.prod
  let L : F.Parameters →ₗ[ℝ] C(Sphere (k+2),ℝ) := (differenceSpace _).subtype.comp F.assemble
  change FiniteDimensional ℝ L.range
  exact Module.Finite.range L

theorem assemble_apply (p : F.Parameters) (u : Sphere (k+2)) :
    (F.assemble p).val u = ⟪u.val,p.1⟫ + ∑ I, (F.liftPiece I (p.2 I)).val u := by
  let ev := ((ContinuousMap.evalCLM ℝ u).toLinearMap).comp (differenceSpace (k+2)).subtype
  change ev (F.assemble p) = _
  simp only [assemble,LinearMap.coprod_apply,LinearMap.sum_apply,LinearMap.comp_apply,
    LinearMap.proj_apply,map_add,map_sum]
  exact congrArg (· + _) (translationDifference_apply p.1 u)

private theorem mean_difference (I : BlockIndex C) (P Q : Body (I.val.card+1)) :
    (∫ u, (asDifference P Q).val u ∂(mixedAreaMeasure I.references)) = 0 ↔
      mixedVolume (Fin.cons P I.references) = mixedVolume (Fin.cons Q I.references) := by
  change shapeTests _ (asDifference P Q) I.references = 0 ↔ _
  rw [shapeTests_difference, mul_eq_zero, sub_eq_zero]
  exact or_iff_right (by positivity)

theorem realize (I : BlockIndex C) (f : F.balanced I) :
    ∃ g : BalancedBlock I, asDifference g.P g.Q = f.val := by
  obtain ⟨P,Q,eq⟩ := f.val.property
  have rep : asDifference P Q = f.val := Subtype.ext eq.symm
  refine ⟨⟨P,Q,(mean_difference I P Q).mp ?_⟩,rep⟩
  rw [rep]
  exact f.property.2

theorem liftPiece_apply (I : BlockIndex C) (p : F.balanced I) (g : BalancedBlock I)
    (eq : asDifference g.P g.Q = p.val) (u : Sphere (k+2)) :
    (F.liftPiece I p).val u = g.eval u.val := by
  change (intrinsicLift _ _ p.val).val u = _
  rw [← eq,intrinsicLift_difference]
  rfl

theorem representation (r : F.space) :
    ∃ (t : Space (k+2)) (g : (I : BlockIndex C) → BalancedBlock I),
      ∀ u : Sphere (k+2), r.val u = ⟪u.val,t⟫ + ∑ I, (g I).eval u.val := by
  obtain ⟨p,eq⟩ := r.property
  choose g hg using fun I => F.realize I (p.2 I)
  refine ⟨p.1,g,fun u => ?_⟩
  change (F.assemble p).val = r.val at eq
  rw [← eq,F.assemble_apply]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun I _ => F.liftPiece_apply I _ _ (hg I) u)

/-- Zero integral, tested with every body in the free slot. -/
theorem integral_zero (r : F.space) (G : Fin k → Body (k+2))
    (same : ∀ (I : BlockIndex C) j, j ∈ I.val → G j = C j) (X : Body (k+2)) :
    (∫ u, r.val u ∂(mixedAreaMeasure (Fin.cons X G))) = 0 := by
  obtain ⟨t,g,rep⟩ := F.representation r
  let μ := (mixedAreaMeasure (Fin.cons X G)).toMeasure
  have hi (I : BlockIndex C) : Integrable (fun u : Sphere (k+2) => (g I).eval u.val) μ :=
    ((asDifference (I.embed (g I).P) (I.embed (g I).Q)).val).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ht : Integrable (fun u : Sphere (k+2) => ⟪u.val,t⟫) μ :=
    (continuous_subtype_val.inner continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [rep]
  rw [integral_add ht (integrable_finsetSum _ (fun I _ => hi I)),integral_finsetSum _ (fun I _ => hi I),
    mixedArea_centered (Fin.cons X G) t,zero_add]
  exact Finset.sum_eq_zero fun I _ => unchanged_block_integral_zero C I (g I) G X (same I)

/-- An element is determined globally by its values on the ball support. -/
theorem faithful (hc : CriticalCollection C) (r : F.space)
    (vanishes : ∀ u ∈ (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support, r.val u = 0) :
    r = 0 := by
  classical
  obtain ⟨p,eq⟩ := r.property
  change (F.assemble p).val = r.val at eq
  choose g hg using fun I => F.realize I (p.2 I)
  have rep (u : Sphere (k+2)) : r.val u = ⟪u.val,p.1⟫ + ∑ I, (g I).eval u.val := by
    rw [← eq,F.assemble_apply]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun I _ => F.liftPiece_apply I _ _ (hg I) u)
  have each (I : BlockIndex C) : ∃ v, (p.2 I).val = translationDifference _ v := by
    obtain ⟨v,hv⟩ := decouple_critical_blocks C hc (ballBody _) Finset.univ p.1 g
      (fun u hu => (rep u).symm.trans (vanishes u hu)) I (Finset.mem_univ I)
      (critical_block_nondegeneracy C I.val hc I.property.2.1).1
    let ell : F.piece I := ⟨translationDifference _ v,F.translations I ⟨v,rfl⟩⟩
    let a : F.piece I := ⟨(p.2 I).val,(p.2 I).property.1⟩
    have same : a = ell := (F.bijective I).1 (by
      funext z
      change (p.2 I).val.val z.val = (translationDifference _ v).val z.val
      rw [← hg I,translationDifference_apply]
      exact hv z.val z.property)
    exact ⟨v,congrArg Subtype.val same⟩
  choose v hv using each
  let w := p.1 + ∑ I, includeCoordinates (collectionSpan C I.val) I.property.2.1 (v I)
  have linear (u : Sphere (k+2)) : r.val u = ⟪u.val,w⟫ := by
    rw [← eq,F.assemble_apply]
    simp only [w,inner_add_right,inner_sum]
    apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro I _
    change (intrinsicLift _ _ (p.2 I).val).val u = _
    rw [hv I,intrinsicLift_translation,translationDifference_apply]
  have trivial := eq_zero_of_inner_zero_on_spanning (critical_ball_support_spans C hc) w
    (fun z hz => (linear z).symm.trans (vanishes z hz))
  apply Subtype.ext
  exact ContinuousMap.ext fun u => by simp [linear u,trivial]

end FrozenInterpolation
end AFEquality.SubspaceProduct
