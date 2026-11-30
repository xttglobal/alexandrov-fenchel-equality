/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FrozenTraceSpace
import AFEquality.FrozenBlockIndices
import AFEquality.CriticalBlockRigidity
import Mathlib.MeasureTheory.VectorMeasure.Basic

/-! Stable transfer of the finite trace space to every frozen tuple. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory FacetMatrix.SimpleFacetChart
open scoped RealInnerProductSpace
variable {k : ℕ} {C : Fin k → Body (k+2)}

namespace FrozenInterpolation

variable (F : FrozenInterpolation C)

/-- Equality of intrinsic traces transfers through an unchanged block for arbitrary
support differences, including differences between two choices of representatives. -/
private theorem lift_agrees (I : BlockIndex C) (a b : differenceSpace (I.val.card+1))
    (eq : EqOn a.val b.val I.directions) (G : Fin k → Body (k+2))
    (same : ∀ j ∈ I.val, G j = C j) (X : Body (k+2)) :
    EqOn (intrinsicLift _ I.property.2.1 a).val (intrinsicLift _ I.property.2.1 b).val
      (mixedAreaMeasure (Fin.cons X G)).toMeasure.support := by
  obtain ⟨P,Q,h⟩ := (a-b).property
  have rep : a-b = asDifference P Q := Subtype.ext h
  have intr : EqOn (sphereSupport P) (sphereSupport Q) I.directions := by
    intro u hu
    apply sub_eq_zero.mp
    exact (congrArg (fun f : differenceSpace _ => f.val u) rep).symm.trans (sub_eq_zero.mpr (eq hu))
  intro u hu
  have transferred := transfer_agreement_unchanged_block C I P Q intr G X same hu
  apply sub_eq_zero.mp
  have lifted := congrArg (intrinsicLift (collectionSpan C I.val) I.property.2.1) rep
  rw [map_sub,intrinsicLift_difference] at lifted
  exact (congrArg (fun f : differenceSpace _ => f.val u) lifted).trans (sub_eq_zero.mpr transferred)

/-- Interpolate a balanced intrinsic term once. Its lift then has the prescribed values
on every ambient area support retaining that block. -/
theorem interpolate_block (I : BlockIndex C) (g : BalancedBlock I) :
    ∃ p : F.balanced I, ∀ (G : Fin k → Body (k+2)), (∀ j ∈ I.val, G j = C j) →
      ∀ (X : Body (k+2)) (u : Sphere (k+2)), u ∈ (mixedAreaMeasure (Fin.cons X G)).toMeasure.support →
        (F.liftPiece I p).val u = g.eval u.val := by
  let b := asDifference g.P g.Q
  obtain ⟨a,eq⟩ := (F.bijective I).2 (intrinsicRestriction I.directions b)
  have agree : EqOn a.val.val b.val I.directions := fun z hz => congrFun eq ⟨z,hz⟩
  have mean : (∫ z, a.val.val z ∂(mixedAreaMeasure I.references)) = 0 := by
    have h := integral_congr_ae (μ := (mixedAreaMeasure I.references).toMeasure)
      (Filter.mem_of_superset Measure.support_mem_ae (fun _ hz => agree hz))
    have bal := shapeTests_difference g.P g.Q I.references
    rw [g.balance,sub_self,mul_zero] at bal
    exact h.trans bal
  refine ⟨⟨a.val,a.property,mean⟩,fun G same X u hu => ?_⟩
  have lifted := lift_agrees I a.val b agree G same X hu
  dsimp only [b] at lifted
  rw [intrinsicLift_difference] at lifted
  exact lifted

/-- The approximating function belongs to the original fixed space for C. -/
theorem transfer (hc : CriticalCollection C) (G : Fin k → Body (k+2))
    (spans : ∀ I, collectionSpan G I = collectionSpan C I)
    (same : ∀ (I : BlockIndex C) j, j ∈ I.val → G j = C j)
    (pol : ∀ j, IsPolytope (G j)) (P Q : Body (k+2))
    (null : (mixedAreaMeasure (Fin.cons P G)).toMeasure = (mixedAreaMeasure (Fin.cons Q G)).toMeasure) :
    ∃ r : F.space, EqOn (sphereSupport P - sphereSupport Q) r.val
      (mixedAreaMeasure (Fin.cons (ballBody _) G)).toMeasure.support := by
  have crit : CriticalCollection G := by
    intro I hi
    rw [collectionRank,spans I]
    exact hc I hi
  obtain ⟨t,g,rep⟩ := (critical_polytopal_area_iff_signed_blocks G crit pol P Q).mp null
  obtain ⟨b,reb⟩ := reindex_frozen_blocks C G spans same g
  choose p hp using fun I => F.interpolate_block I (b I)
  let params : F.Parameters := (t,p)
  refine ⟨⟨(F.assemble params).val,⟨params,rfl⟩⟩,fun u hu => ?_⟩
  change h P u.val - h Q u.val = (F.assemble params).val u
  rw [F.assemble_apply,rep u hu,reb u.val]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun I _ => (hp I G (same I) (ballBody _) u hu).symm)

/-- In any representation of a member as a support difference, the two bodies give
identical free-slot area measures whenever all original blocks are retained. -/
theorem area_null (r : F.space) (P Q : Body (k+2)) (rep : r.val = sphereSupport P - sphereSupport Q)
    (G : Fin k → Body (k+2)) (same : ∀ (I : BlockIndex C) j, j ∈ I.val → G j = C j) :
    (mixedAreaMeasure (Fin.cons P G)).toMeasure = (mixedAreaMeasure (Fin.cons Q G)).toMeasure := by
  apply (area_eq_iff_pairings P Q G).mpr
  intro X
  have zero := F.integral_zero r G same X
  rw [rep] at zero
  change shapeTests _ (asDifference P Q) (Fin.cons X G) = 0 at zero
  rw [shapeTests_difference,mul_eq_zero] at zero
  exact (afVolume_comm X P G).trans
    ((sub_eq_zero.mp (zero.resolve_left (by positivity))).trans (afVolume_comm Q X G))

/-- The multilinear test in part (a) with support differences in any subset of
the free reference slots. Each summand is evaluated on a body tuple. -/
theorem signed_integral_zero (r : F.space) (G H : Fin k → Body (k+2)) (D : Finset (Fin k))
    (free : ∀ I : BlockIndex C, Disjoint I.val D)
    (same : ∀ (I : BlockIndex C) j, j ∈ I.val → G j = C j) (X : Body (k+2)) :
    ∑ J ∈ D.powerset, (-1:ℝ)^J.card *
      (∫ u, r.val u ∂(mixedAreaMeasure (Fin.cons X (J.piecewise H G)))) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro J hJ
  have sub := Finset.mem_powerset.mp hJ
  rw [F.integral_zero r _ (fun I j hj => (Finset.piecewise_eq_of_notMem _ _ _
    (fun h => Finset.disjoint_left.mp (free I) hj (sub h))).trans (same I j hj)) X,mul_zero]

/-- With differences in the slots of D, the two free-slot measures are equal as
signed measures. The negative body H is selected precisely in the slots of J. -/
theorem signed_area_null (r : F.space) (P Q : Body (k+2)) (rep : r.val = sphereSupport P - sphereSupport Q)
    (G H : Fin k → Body (k+2)) (D : Finset (Fin k)) (free : ∀ I : BlockIndex C, Disjoint I.val D)
    (same : ∀ (I : BlockIndex C) j, j ∈ I.val → G j = C j) :
    (∑ J ∈ D.powerset, ((-1:ℝ)^J.card) •
      (mixedAreaMeasure (Fin.cons P (J.piecewise H G))).toMeasure.toSignedMeasure) =
    ∑ J ∈ D.powerset, ((-1:ℝ)^J.card) •
      (mixedAreaMeasure (Fin.cons Q (J.piecewise H G))).toMeasure.toSignedMeasure := by
  classical
  apply Finset.sum_congr rfl
  intro J hJ
  have keep (I : BlockIndex C) j (hj : j ∈ I.val) : J.piecewise H G j = C j :=
    (J.piecewise_eq_of_notMem H G (fun h => Finset.disjoint_left.mp (free I) hj (Finset.mem_powerset.mp hJ h))).trans
      (same I j hj)
  have eq := F.area_null r P Q rep _ keep
  exact congrArg (((-1:ℝ)^J.card) • ·) (Measure.toSignedMeasure_congr eq)

/-- The homogeneous support difference vanishes at every ambient vector when its
frozen trace vanishes on the ball support. -/
theorem homogeneous_vanishes (hc : CriticalCollection C) (r : F.space)
    (P Q : Body (k+2)) (rep : r.val = sphereSupport P - sphereSupport Q)
    (zero : ∀ u ∈ (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support, r.val u = 0)
    (x : Space (k+2)) : h P x - h Q x = 0 := by
  have vanish := F.faithful hc r zero
  have on (u : Sphere (k+2)) : h P u.val - h Q u.val = 0 :=
    (congrArg (fun f : C(Sphere (k+2),ℝ) => f u) rep).symm.trans
      (congrArg (fun f : F.space => f.val u) vanish)
  by_cases hx : x = 0
  · subst x
    have h0 (K : Body (k+2)) : h K 0 = 0 := by simpa using h_smul_normal K (0 : Space (k+2)) (c:=0) le_rfl
    rw [h0,h0,sub_self]
  let u := unitDirection x hx
  have scale : ‖x‖ • u.val = x := NormedSpace.norm_smul_normalize x
  calc h P x - h Q x = h P (‖x‖ • u.val) - h Q (‖x‖ • u.val) := by rw [scale]
       _ = 0 := by rw [h_smul_normal P _ (norm_nonneg x),h_smul_normal Q _ (norm_nonneg x),← mul_sub,on,mul_zero]

end FrozenInterpolation

/-- A single finite-dimensional space for C, with its integral, faithfulness and
transfer properties. -/
structure FrozenTraceLaws (C : Fin k → Body (k+2)) (V : Submodule ℝ C(Sphere (k+2),ℝ)) : Prop where
  finite : FiniteDimensional ℝ V
  difference (r : V) : r.val ∈ differenceSpace (k+2)
  representation (r : V) : ∃ (t : Space (k+2)) (g : (I : BlockIndex C) → BalancedBlock I),
    ∀ u : Sphere (k+2), r.val u = ⟪u.val,t⟫ + ∑ I, (g I).eval u.val
  integral_zero (r : V) (G : Fin k → Body (k+2)) (same : ∀ (I : BlockIndex C) j, j ∈ I.val → G j = C j)
    (X : Body (k+2)) : (∫ u, r.val u ∂(mixedAreaMeasure (Fin.cons X G))) = 0
  faithful (r : V) :
    (∀ u ∈ (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support, r.val u = 0) → r = 0
  transfer (G : Fin k → Body (k+2)) (spans : ∀ I, collectionSpan G I = collectionSpan C I)
    (same : ∀ (I : BlockIndex C) j, j ∈ I.val → G j = C j) (pol : ∀ j, IsPolytope (G j))
    (P Q : Body (k+2)) :
    (mixedAreaMeasure (Fin.cons P G)).toMeasure = (mixedAreaMeasure (Fin.cons Q G)).toMeasure →
    ∃ r : V, EqOn (sphereSupport P - sphereSupport Q) r.val
      (mixedAreaMeasure (Fin.cons (ballBody _) G)).toMeasure.support

theorem exists_frozen_trace_space (C : Fin k → Body (k+2)) (hc : CriticalCollection C)
    (pol : ∀ (I : BlockIndex C) j, j ∈ I.val → IsPolytope (C j)) :
    ∃ V : Submodule ℝ C(Sphere (k+2),ℝ), FrozenTraceLaws C V := by
  let F := FrozenInterpolation.ofPolytopalBlocks C hc pol
  refine ⟨F.space,F.finite_space,?_,F.representation,F.integral_zero,F.faithful hc,F.transfer hc⟩
  rintro ⟨r,p,eq⟩
  change (F.assemble p).val = r at eq
  exact eq ▸ (F.assemble p).property

end AFEquality.SubspaceProduct
