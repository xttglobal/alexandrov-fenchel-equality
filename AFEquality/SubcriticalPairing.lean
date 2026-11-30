/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ProjectedCriticality

/-! The mixed-volume pairing and its equality case descend to the critical quotient. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set
open scoped InnerProductSpace

variable {n q r k : ℕ}

/-- Splitting an ordered family into a selected subfamily and its complement preserves multiplicities. -/
theorem partition_list {α : Type*} (C : Fin k → α) (I : Finset (Fin k)) :
    (List.ofFn C).Perm (List.ofFn (C ∘ Iᶜ.orderEmbOfFin rfl) ++ List.ofFn (C ∘ I.orderEmbOfFin rfl)) := by
  classical
  let selected (s : Finset (Fin k)) := List.ofFn (s.orderEmbOfFin rfl)
  have mem (s : Finset (Fin k)) (i : Fin k) : i ∈ selected s ↔ i ∈ s := by
    change i ∈ List.ofFn (s.orderEmbOfFin rfl) ↔ _
    rw [List.mem_ofFn', s.range_orderEmbOfFin]
    rfl
  have nd (s : Finset (Fin k)) : (selected s).Nodup := List.nodup_ofFn.mpr (s.orderEmbOfFin rfl).injective
  have disj : List.Disjoint (selected Iᶜ) (selected I) := by
    intro i hi hj
    exact (Finset.mem_compl.mp ((mem _ _).mp hi)) ((mem _ _).mp hj)
  have h : (List.finRange k).Perm (selected Iᶜ ++ selected I) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange k) (List.nodup_append'.mpr ⟨nd _,nd _,disj⟩)).mpr
    intro i
    by_cases hi : i ∈ I <;> simp [mem,hi]
  have hh := h.map C
  simpa only [selected, List.map_append, ← List.ofFn_eq_map, List.map_ofFn] using hh

/-- The orthogonal product identity depends only on the multiset of constrained and free slots. -/
theorem mixedVolume_of_partition (hn : n=q+r) (S : Submodule ℝ (Space n))
    (d : Module.finrank ℝ S = r) (c : Module.finrank ℝ Sᗮ = q) (D : Fin n → Body n)
    (A : Fin r → Body n) (B : Fin q → Body n)
    (hA : ∀ i, (affineSpan ℝ (A i : Set (Space n))).direction ≤ S)
    (hD : (List.ofFn D).Perm (List.ofFn B ++ List.ofFn A)) :
    (n.choose r : ℝ) * mixedVolume D = mixedVolume (orthogonalBody S d ∘ A) *
      mixedVolume (orthogonalBody Sᗮ c ∘ B) := by
  subst n
  have hm : mixedVolume D = mixedVolume (Fin.append B A) := by
    unfold mixedVolume
    rw [List.ofFn_fin_append, volumeDifferences_perm hD]
  rw [hm]
  exact mixedVolume_subspace_product S d A B hA

/-- The dimension of the reduced AF problem is the number of remaining references plus two. -/
theorem pairing_complement_dimension (C : Fin k → Body (k+2)) (I : Finset (Fin k))
    (d : collectionRank C I = I.card) : Module.finrank ℝ (collectionSpan C I)ᗮ = Iᶜ.card + 2 := by
  have h := reference_complement_dimension C I d
  have hcard : Iᶜ.card + I.card = k := by simp
  omega

private theorem critical_change_dimension {n q r l : ℕ} (S : Submodule ℝ (Space n))
    (dq : Module.finrank ℝ S = q) (dr : Module.finrank ℝ S = r) (T : Fin l → Body n)
    (h : CriticalCollection (orthogonalBody S dq ∘ T)) : CriticalCollection (orthogonalBody S dr ∘ T) := by
  subst q
  subst r
  exact h

/-- For an AF reference collection the projected problem has exactly two free slots. -/
theorem exists_critical_orthogonal_factor (C : Fin k → Body (k+2)) (hc : EssentialCollection C) :
    ∃ (I : Finset (Fin k)) (d : collectionRank C I = I.card),
      (∀ J, collectionRank C J = J.card → J ⊆ I) ∧
      0 < mixedVolume (orthogonalBody (collectionSpan C I) d ∘ C ∘ I.orderEmbOfFin rfl) ∧
      CriticalCollection (orthogonalBody (collectionSpan C I)ᗮ (pairing_complement_dimension C I d) ∘
        C ∘ Iᶜ.orderEmbOfFin rfl) := by
  obtain ⟨I,d,hm,hpos,hD⟩ := exists_rank_equal_positive_critical C hc
  exact ⟨I,d,hm,hpos,critical_change_dimension _ _ _ _ hD⟩

/-- Exact product formula with both free slots exposed. The same positive scalar relates every test
pairing in the ambient space to its orthogonal projection. -/
theorem afVolume_rank_equal_product (C : Fin k → Body (k+2)) (I : Finset (Fin k))
    (d : collectionRank C I = I.card) (K L : Body (k+2)) :
    let proj := orthogonalBody (collectionSpan C I)ᗮ (pairing_complement_dimension C I d)
    ((k+2).choose I.card : ℝ) * afVolume K L C =
      mixedVolume (orthogonalBody (collectionSpan C I) d ∘ C ∘ I.orderEmbOfFin rfl) *
        afVolume (proj K) (proj L) (proj ∘ C ∘ Iᶜ.orderEmbOfFin rfl) := by
  dsimp only
  let S := collectionSpan C I
  let A := C ∘ I.orderEmbOfFin rfl
  let R := C ∘ Iᶜ.orderEmbOfFin rfl
  let π := orthogonalBody Sᗮ (pairing_complement_dimension C I d)
  have ho {m : ℕ} (P : Body (k+2)) (F : Fin m → Body (k+2)) :
      π ∘ Fin.cons P F = Fin.cons (π P) (π ∘ F) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have hcard : Iᶜ.card + I.card = k := by simp
  have h := mixedVolume_of_partition (n := k+2) (q := Iᶜ.card+2) (r := I.card) (by omega)
    S d (pairing_complement_dimension C I d) (Fin.cons K (Fin.cons L C)) A
    (Fin.cons K (Fin.cons L R)) (fun i => Finset.le_sup
      (f := fun j => (affineSpan ℝ (C j : Set (Space (k+2)))).direction) (I.orderEmbOfFin_mem rfl i))
    (by simpa only [List.ofFn_cons, List.cons_append] using ((partition_list C I).cons L).cons K)
  change _ = _ * mixedVolume (π ∘ Fin.cons K (Fin.cons L R)) at h
  rw [ho, ho] at h
  exact h

/-- The two-body equality case holds precisely when it holds for the two orthogonal projections. -/
theorem afEqualityCase_projected_iff (C : Fin k → Body (k+2)) (I : Finset (Fin k))
    (d : collectionRank C I = I.card) (hc : EssentialCollection C) (K L : Body (k+2)) :
    let π := orthogonalBody (collectionSpan C I)ᗮ (pairing_complement_dimension C I d)
    AFEqualityCase K L C ↔ AFEqualityCase (π K) (π L) (π ∘ C ∘ Iᶜ.orderEmbOfFin rfl) := by
  dsimp only
  let π := orthogonalBody (collectionSpan C I)ᗮ (pairing_complement_dimension C I d)
  let D := π ∘ C ∘ Iᶜ.orderEmbOfFin rfl
  let a := mixedVolume (orthogonalBody (collectionSpan C I) d ∘ C ∘ I.orderEmbOfFin rfl)
  let b : ℝ := (k+2).choose I.card
  have ha : 0 < a := intrinsic_mixedVolume_pos C I d hc
  have hb : 0 < b := by
    have hk : I.card ≤ k := I.card_le_univ.trans_eq (Fintype.card_fin k)
    change 0 < (((k+2).choose I.card : ℕ) : ℝ)
    exact_mod_cast Nat.choose_pos (show I.card ≤ k+2 by omega)
  have pair (P Q : Body (k+2)) : afVolume P Q C = (a/b) * afVolume (π P) (π Q) D := by
    apply mul_left_cancel₀ hb.ne'
    calc b * afVolume P Q C = a * afVolume (π P) (π Q) D := afVolume_rank_equal_product C I d P Q
         _ = b * ((a/b) * afVolume (π P) (π Q) D) := by field_simp
  unfold AFEqualityCase
  rw [pair, pair K K, pair L L, mul_pow]
  have hmul : (a / b * afVolume (π K) (π K) D) * (a / b * afVolume (π L) (π L) D) =
      (a/b)^2 * (afVolume (π K) (π K) D * afVolume (π L) (π L) D) := by ring
  rw [hmul, mul_right_inj' (pow_ne_zero 2 (div_ne_zero ha.ne' hb.ne'))]

end AFEquality.SubspaceProduct
