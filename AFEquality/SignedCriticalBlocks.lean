/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.IntrinsicDecomposition
import AFEquality.SupercriticalRigidity
import AFEquality.CriticalBlockTests

/-! Fixed-scale null differences, indexed once by every maximal critical
set. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory FacetMatrix FacetMatrix.SimpleFacetChart
open scoped RealInnerProductSpace
variable {k : ℕ}

abbrev BlockIndex (C : Fin k → Body (k+2)) := {I : Finset (Fin k) // MaximalCriticalSet C I}

noncomputable instance blockIndexFintype (C : Fin k → Body (k+2)) : Fintype (BlockIndex C) :=
  Fintype.ofFinite _

def BlockIndex.references {C : Fin k → Body (k+2)} (I : BlockIndex C) :
    Fin I.val.card → Body (I.val.card+1) :=
  orthogonalBody (collectionSpan C I.val) I.property.2.1 ∘ C ∘ I.val.orderEmbOfFin rfl

def BlockIndex.embed {C : Fin k → Body (k+2)} (I : BlockIndex C) : Body (I.val.card+1) → Body (k+2) :=
  includeBody (collectionSpan C I.val) I.property.2.1

structure BalancedBlock {C : Fin k → Body (k+2)} (I : BlockIndex C) where
  P : Body (I.val.card+1)
  Q : Body (I.val.card+1)
  balance : mixedVolume (Fin.cons P I.references) = mixedVolume (Fin.cons Q I.references)

def BalancedBlock.eval {C : Fin k → Body (k+2)} {I : BlockIndex C} (g : BalancedBlock I) (x : Space (k+2)) :=
  h (I.embed g.P) x - h (I.embed g.Q) x

def emptyBalancedBlock {C : Fin k → Body (k+2)} (I : BlockIndex C) : BalancedBlock I := ⟨0,0,rfl⟩

def SignedBlockDecomposition (C : Fin k → Body (k+2)) (P Q : Body (k+2)) : Prop :=
  ∃ (s : Space (k+2)) (g : (I : BlockIndex C) → BalancedBlock I),
    ∀ z ∈ (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support,
      h P z.val-h Q z.val=⟪z.val,s⟫+∑ I, (g I).eval z.val

theorem signed_blocks_of_supported_translate (C : Fin k → Body (k+2)) (P Q : Body (k+2))
    (s : Space (k+2)) (val : ∀ z ∈ (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support,
      h P z.val-h Q z.val = ⟪z.val,s⟫) : SignedBlockDecomposition C P Q := by
  exact ⟨s,emptyBalancedBlock,fun z hz => by simpa [emptyBalancedBlock,BalancedBlock.eval] using val z hz⟩

theorem area_eq_of_signed_blocks (C : Fin k → Body (k+2)) (X Y : Body (k+2))
    (dec : SignedBlockDecomposition C X Y) :
    (mixedAreaMeasure (Fin.cons X C)).toMeasure = (mixedAreaMeasure (Fin.cons Y C)).toMeasure := by
  obtain ⟨s,g,eq⟩ := dec
  apply (area_eq_iff_pairings X Y C).mpr
  intro T
  let μ := (mixedAreaMeasure (Fin.cons T C)).toMeasure
  let area := mixedAreaMeasure_represents (Fin.cons T C)
  letI := area.1
  have integ (M : Body (k+2)) : Integrable (sphereSupport M) μ :=
    (sphereSupport M).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have incl := area_support_subset_ball (fun Z => (mixedAreaMeasure (Fin.cons Z C)).toMeasure)
    (fun _ => mixedAreaMeasure_represents _) T
  have integral_zero (I : BlockIndex C) : ∫ w : Sphere (k+2), (g I).eval w.val ∂μ = 0 := by
    change (∫ w, sphereSupport (I.embed (g I).P) w - sphereSupport (I.embed (g I).Q) w ∂μ) = 0
    rw [integral_sub (integ _) (integ _),area.2,area.2,sub_eq_zero]
    exact congrArg (fun v : ℝ => ((k+2:ℕ):ℝ)*v) (equal_pairings_of_intrinsic C I.val I.property.2.1
      (g I).P (g I).Q (g I).balance T)
  have identity := integral_congr_ae (μ:=μ) (Filter.mem_of_superset Measure.support_mem_ae
    (fun w hw => show sphereSupport X w-sphereSupport Y w = sphereSupport (pointBody s) w+
        ∑ I, (g I).eval w.val by change h X w.val-h Y w.val = h (pointBody s) w.val + _; rw [h_point]; exact eq w (incl hw)))
  have gi (i : BlockIndex C) : Integrable (fun w : Sphere (k+2) => (g i).eval w.val) μ :=
    (integ (i.embed (g i).P)).sub (integ (i.embed (g i).Q))
  rw [integral_sub (integ X) (integ Y),integral_add (integ _) (integrable_finsetSum _ fun i _ => gi i),
    integral_finsetSum _ (fun i _ => gi i),area.2,area.2,area.2,mixedVolume_point (i:=0) (v:=s) (Fin.cons_zero ..),
    mul_zero,zero_add] at identity
  simp only [integral_zero,Finset.sum_const_zero] at identity
  rw [← mul_sub] at identity
  have orig := sub_eq_zero.mp ((mul_eq_zero.mp identity).resolve_left (by positivity))
  exact (afVolume_comm T X C).trans (orig.trans (afVolume_comm Y T C))

theorem intrinsicDecomposition_of_signed_blocks (C : Fin k → Body (k+2)) (X Y : Body (k+2)) {a : ℝ}
    (ha : 0 < a) (dec : SignedBlockDecomposition C X (a • Y)) :
    IntrinsicDecomposition C X Y (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure.support := by
  obtain ⟨s,g,eq⟩ := dec
  let e := (Fintype.equivFin (BlockIndex C)).symm
  refine ⟨a,ha,s,_,fun j => (e j).val,fun j => (e j).property,fun j => (g (e j)).P,fun j => (g (e j)).Q,
    fun j => (g (e j)).balance,fun w hw => ?_⟩
  have val := eq w hw
  rw [h_smul ha.le] at val
  exact val.trans (congrArg (⟪w.val,s⟫+·) (e.sum_comp (fun I => (g I).eval w.val)).symm)

end AFEquality.SubspaceProduct
