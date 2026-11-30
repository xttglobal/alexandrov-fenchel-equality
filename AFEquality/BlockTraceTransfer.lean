/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CriticalBlockDecoupling
import AFEquality.DistinguishedSlotBalance

/-! Transfer of intrinsic translations to every support retaining the
block, and subtraction of balanced block terms. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {k n : ℕ}

def BalancedBlock.sub {C : Fin k → Body (k+2)} {I : BlockIndex C} (g f : BalancedBlock I) :
    BalancedBlock I := by
  refine ⟨g.P+f.Q,g.Q+f.P,?_⟩
  have add (P Q : Body (I.val.card+1)) : mixedVolume (Fin.cons (P+Q) I.references) =
      mixedVolume (Fin.cons P I.references)+mixedVolume (Fin.cons Q I.references) := by
    simpa using mixedVolume_first_perturb I.references P Q (a:=1) zero_le_one
  rw [add,add,g.balance,f.balance]

theorem BalancedBlock.sub_eval {C : Fin k → Body (k+2)} {I : BlockIndex C} (g f : BalancedBlock I) (x : Space (k+2)) :
    (g.sub f).eval x=g.eval x-f.eval x := by
  change h (includeBody _ _ (g.P+f.Q)) x-h (includeBody _ _ (g.Q+f.P)) x=_
  simp only [BalancedBlock.eval,BlockIndex.embed,h_includeBody,h_add]
  ring

private theorem balanced_of_agreement (A : Fin n → Body (n+1)) (M N : Body (n+1))
    (on : EqOn (sphereSupport M) (sphereSupport N) (mixedAreaMeasure A).toMeasure.support) :
    mixedVolume (Fin.cons M A)=mixedVolume (Fin.cons N A) := by
  have same := integral_congr_ae (μ:=(mixedAreaMeasure A).toMeasure) (Filter.mem_of_superset Measure.support_mem_ae
    (fun z h => on h))
  rw [(mixedAreaMeasure_represents _).2,(mixedAreaMeasure_represents _).2] at same
  exact mul_left_cancel₀ (by positivity : ((n+1:ℕ):ℝ) ≠ 0) same

theorem transfer_agreement_unchanged_block (C : Fin k → Body (k+2)) (I : BlockIndex C)
    (M N : Body (I.val.card+1)) (on : EqOn (sphereSupport M) (sphereSupport N) (mixedAreaMeasure I.references).toMeasure.support)
    (G : Fin k → Body (k+2)) (X : Body (k+2)) (same : ∀ j ∈ I.val, G j=C j) :
    EqOn (sphereSupport (I.embed M)) (sphereSupport (I.embed N)) (mixedAreaMeasure (Fin.cons X G)).toMeasure.support := by
  let H := hullPair M N
  let μ := (mixedAreaMeasure (Fin.cons X G)).toMeasure
  have atH (P : Body (I.val.card+1)) (intr : EqOn (sphereSupport H) (sphereSupport P) (mixedAreaMeasure I.references).toMeasure.support)
      (bound : ∀ u, h P u ≤ h H u) :
      EqOn (sphereSupport (I.embed H)) (sphereSupport (I.embed P)) μ.support := by
    let term : BalancedBlock I := ⟨H,P,balanced_of_agreement I.references H P intr⟩
    have zero := unchanged_block_integral_zero C I term G X same
    let F := sphereSupport (I.embed H)-sphereSupport (I.embed P)
    have integr := F.continuous.integrable_of_hasCompactSupport (μ:=μ) (HasCompactSupport.of_compactSpace _)
    have nn (u : Sphere (k+2)) : 0 ≤ F u := by
      apply sub_nonneg.mpr
      change h (includeBody _ _ P) u.val ≤ h (includeBody _ _ H) u.val
      rw [h_includeBody,h_includeBody]
      apply bound
    have ae := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall nn) integr).mp zero
    exact fun u hu => sub_eq_zero.mp (Measure.support_subset_of_isClosed (isClosed_eq F.continuous continuous_const) ae hu)
  have p := atH M (fun u hu => by change h H u.val=h M u.val; rw [h_hullPair,show h N u.val=h M u.val from (on hu).symm,max_self])
    (fun x => (le_max_left ..).trans_eq (h_hullPair M N x).symm)
  have q := atH N (fun u hu => by change h H u.val=h N u.val; rw [h_hullPair,show h M u.val=h N u.val from on hu,max_self])
    (fun x => (le_max_right ..).trans_eq (h_hullPair M N x).symm)
  exact p.symm.trans q

theorem transfer_linear_unchanged_block (C : Fin k → Body (k+2)) (I : BlockIndex C) (g : BalancedBlock I)
    (v : Space (I.val.card+1)) (linear : ∀ u ∈ (mixedAreaMeasure I.references).toMeasure.support,
      sphereSupport g.P u - sphereSupport g.Q u = ⟪u.val,v⟫)
    (G : Fin k → Body (k+2)) (X : Body (k+2)) (same : ∀ j ∈ I.val, G j=C j) :
    ∀ u ∈ (mixedAreaMeasure (Fin.cons X G)).toMeasure.support,
      g.eval u.val = ⟪u.val,includeCoordinates (collectionSpan C I.val) I.property.2.1 v⟫ := by
  let S := collectionSpan C I.val
  let d := I.property.2.1
  have intr : EqOn (sphereSupport g.P) (sphereSupport (g.Q+pointBody v)) (mixedAreaMeasure I.references).toMeasure.support := by
    intro u hu
    change h g.P u.val = h (g.Q+pointBody v) u.val
    rw [h_add,h_point]
    exact sub_eq_iff_eq_add'.mp (linear u hu)
  intro u hu
  have eq := transfer_agreement_unchanged_block C I g.P (g.Q+pointBody v) intr G X same hu
  change h (includeBody S d g.P) u.val = h (includeBody S d (g.Q+pointBody v)) u.val at eq
  rw [h_includeBody,h_includeBody,h_add,h_point] at eq
  change h (includeBody S d g.P) u.val-h (includeBody S d g.Q) u.val=_
  rw [h_includeBody,h_includeBody,eq,add_sub_cancel_left,real_inner_comm (includeCoordinates S d v) u.val,
    inner_include,real_inner_comm v _]

end AFEquality.SubspaceProduct
