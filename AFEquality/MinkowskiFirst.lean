/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.OrdinaryInequality
import AFEquality.EssentialCriterion
import Mathlib.Data.List.Count

/-! Minkowski's first inequality from consecutive Alexandrov–Fenchel inequalities. -/

noncomputable section
namespace AFEquality
open Set
variable {m n : ℕ}

private theorem endpoint_of_log_concavity (v : ℕ → ℝ) (pos : ∀ k ≤ m+2, 0 < v k)
    (af : ∀ k ≤ m, v (k+2)*v k ≤ v (k+1)^2) :
    v (m+2) * (v 0)^(m+1) ≤ (v 1)^(m+2) := by
  let r (k : ℕ) := v (k+1) / v k
  have decrease (k : ℕ) (h : k ≤ m) : r (k+1) ≤ r k := by
    apply (div_le_div_iff₀ (pos (k+1) (by omega)) (pos k (by omega))).mpr
    simpa [sq] using af k h
  have max (k : ℕ) (h : k ≤ m+1) : r k ≤ r 0 := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (decrease k (by omega)).trans (ih (by omega))
  have nonneg : 0 ≤ r 0 := div_nonneg (pos 1 (by omega)).le (pos 0 (by omega)).le
  have grow (k : ℕ) (h : k ≤ m+2) : v k ≤ (r 0)^k * v 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have step := (div_le_iff₀ (pos k (by omega))).mp (max k (by omega))
      calc v (k+1) ≤ r 0 * v k := step
           _ ≤ r 0 * ((r 0)^k * v 0) := mul_le_mul_of_nonneg_left (ih (by omega)) nonneg
           _ = _ := by rw [pow_succ]; ring
  have p0 := pos 0 (by omega)
  have up := mul_le_mul_of_nonneg_right (grow (m+2) le_rfl) (pow_nonneg p0.le (m+1))
  apply up.trans_eq
  change (v 1 / v 0)^(m+2)*v 0*(v 0)^(m+1) = _
  rw [div_pow,show (v 0)^(m+2) = (v 0)^(m+1)*v 0 from pow_succ _ _]
  field_simp [p0.ne']

private def mixture {N : ℕ} (K M : Body n) (p : ℕ) (i : Fin N) : Body n :=
  if i.val < p then K else M

private theorem mixture_list {N : ℕ} (K M : Body n) (p : ℕ) :
    List.ofFn (mixture (N:=N) K M p) = List.replicate (min N p) K ++ List.replicate (N-p) M := by
  induction N generalizing p with
  | zero => simp
  | succ N ih =>
    cases p with
    | zero => simp [mixture,List.ofFn_const,List.replicate_succ]
    | succ p =>
      rw [List.ofFn_succ]
      have tail : (fun i : Fin N => mixture K M (p+1) i.succ) = mixture K M p := by
        funext i; simp [mixture]
      rw [tail,ih]
      simp [mixture,Nat.succ_sub_succ_eq_sub,List.replicate_succ]

private theorem mixed_perm (D E : Fin n → Body n) (p : (List.ofFn D).Perm (List.ofFn E)) :
    mixedVolume D = mixedVolume E := by rw [mixedVolume,mixedVolume,volumeDifferences_perm p]

private theorem mixture_log_concave (K M : Body (m+2)) (p : ℕ) (hp : p ≤ m) :
    mixedVolume (mixture K M (p+2))*mixedVolume (mixture K M p) ≤ mixedVolume (mixture K M (p+1))^2 := by
  classical
  let C : Fin m → Body (m+2) := mixture K M p
  have pair (A B : Body (m+2)) (k : ℕ) (h : k ≤ m+2)
      (delta : ∀ z, (if A = z then 1 else 0) + (if B = z then 1 else 0) +
        ((if K = z then p else 0) + (if M = z then m-p else 0)) =
        (if K = z then k else 0) + (if M = z then m+2-k else 0)) :
      afVolume A B C = mixedVolume (mixture K M k) := by
    apply mixed_perm
    rw [List.ofFn_cons,List.ofFn_cons]
    change (A::B::List.ofFn (mixture (N:=m) K M p)).Perm _
    rw [mixture_list,mixture_list,Nat.min_eq_right hp,Nat.min_eq_right h,List.perm_iff_count]
    intro z
    simp only [List.count_cons,List.count_append,List.count_replicate,beq_iff_eq]
    exact (by simpa only [add_comm,add_left_comm,add_assoc] using delta z)
  have kk := pair K K (p+2) (by omega) (fun z => by split_ifs <;> omega)
  have mm := pair M M p (by omega) (fun z => by split_ifs <;> omega)
  have km := pair K M (p+1) (by omega) (fun z => by split_ifs <;> omega)
  simpa only [kk,mm,km] using alexandrov_fenchel m K M C

theorem full_direction_of_volume {K : Body (m+2)} (pos : 0 < bodyVolume K) :
    (affineSpan ℝ (K : Set (Space (m+2)))).direction = ⊤ := by
  let D : Fin (m+2) → Body (m+2) := fun _ => K
  have pv : 0 < mixedVolume D := by simpa only [D,mixedVolume_self] using pos
  have all := (mixedVolume_pos_iff_essentialCollection D).mp pv Finset.univ
  let S := (affineSpan ℝ (K : Set (Space (m+2)))).direction
  have es : collectionSpan D Finset.univ = S := Finset.sup_const Finset.univ_nonempty S
  change (Finset.univ : Finset (Fin (m+2))).card ≤ Module.finrank ℝ (collectionSpan D Finset.univ) at all
  rw [es,Finset.card_univ,Fintype.card_fin] at all
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  simpa only [finrank_euclideanSpace,Fintype.card_fin] using all

/-- Minkowski's first inequality for all compact convex bodies of dimension at least two,
including bodies with zero ambient volume. -/
theorem minkowski_first_inequality (K M : Body (m+2)) :
    bodyVolume K * bodyVolume M^(m+1) ≤
      mixedVolume (Fin.cons K (fun _ : Fin (m+1) => M))^(m+2) := by
  classical
  have rhs := pow_nonneg (mixedVolume_nonneg_of_area (mixedAreaMeasure_represents (fun _ : Fin (m+1) => M)) K) (m+2)
  by_cases hk : bodyVolume K = 0
  · simpa [hk] using rhs
  by_cases hm : bodyVolume M = 0
  · simpa [hm] using rhs
  have fullK := full_direction_of_volume (K:=K) (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hk))
  have fullM := full_direction_of_volume (K:=M) (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hm))
  let v := fun p : ℕ => mixedVolume (mixture K M p)
  have pos (k : ℕ) (_ : k ≤ m+2) : 0 < v k := by
    apply (mixedVolume_pos_iff_essentialCollection _).mpr
    intro I
    rcases I.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · simp
    have fi : (affineSpan ℝ (mixture K M k i : Set (Space (m+2)))).direction = ⊤ := by
      by_cases z : i.val < k <;> simp [mixture,z,fullK,fullM]
    have le : (affineSpan ℝ (mixture K M k i : Set (Space (m+2)))).direction ≤ collectionSpan (mixture K M k) I :=
      Finset.le_sup (f:=fun j => (affineSpan ℝ (mixture K M k j : Set (Space (m+2)))).direction) hi
    have top : collectionSpan (mixture K M k) I = ⊤ := top_unique (fi ▸ le)
    change I.card ≤ Module.finrank ℝ (collectionSpan (mixture K M k) I)
    rw [top,finrank_top,finrank_euclideanSpace,Fintype.card_fin]
    simpa using I.card_le_univ
  have e := endpoint_of_log_concavity v pos (mixture_log_concave K M)
  have endK : v (m+2) = bodyVolume K := by
    change mixedVolume _ = _
    have id : mixture (N:=m+2) K M (m+2) = fun _ => K := funext fun i => if_pos i.isLt
    rw [id,mixedVolume_self]
  have endM : v 0 = bodyVolume M := by
    have id : mixture (N:=m+2) K M 0 = fun _ => M := funext fun _ => if_neg (Nat.not_lt_zero _)
    change mixedVolume _ = _
    rw [id,mixedVolume_self]
  have one : v 1 = mixedVolume (Fin.cons K (fun _ : Fin (m+1) => M)) := by
    apply mixed_perm
    have eq : mixture (N:=m+2) K M 1 = Fin.cons K (fun _ : Fin (m+1) => M) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [mixture]
    rw [eq]
  rwa [endK,endM,one] at e

end AFEquality
