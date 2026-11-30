/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CubeZeros

/-! Finite-cube Poincaré–Miranda dependency. The proof uses the Kuhn triangulation of the cube. -/

set_option autoImplicit false

namespace AFEquality.Cubical

open Set

/-- The `j`-th vertex of the Kuhn simplex with base `b` and order `π`: the first
`j` steps of the walk `b, b + e_{π 0}, b + e_{π 0} + e_{π 1}, …, b + 1` that
visits `n + 1` of the `2^n` corners of one unit sub-cube. -/
def kuhnVertex {n : ℕ} (b : Fin n → ℕ) (π : Equiv.Perm (Fin n)) (j : ℕ) : Fin n → ℕ :=
  fun i => b i + if (π.symm i : ℕ) < j then 1 else 0

theorem kuhnVertex_eq_corner {n : ℕ} (b : Fin n → ℕ) (π : Equiv.Perm (Fin n)) (j : ℕ) :
    kuhnVertex b π j = corner b (fun i => decide ((π.symm i : ℕ) < j)) := by
  funext i
  simp only [kuhnVertex, corner, decide_eq_true_eq]

/-- **Sperner's lemma for the Kuhn triangulation of the cube.** A labelling of the
grid `{0,…,N}^n` by `n + 1` labels that avoids label `i` on the face `x i = 0`
and keeps the label at most `i` on the face `x i = N` has a fully labelled Kuhn
simplex. Pure finite combinatorics; proved in `KuhnParity.lean`. -/
def KuhnSperner (n : ℕ) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ ℓ : (Fin n → ℕ) → Fin (n + 1),
    (∀ x, (∀ j, x j ≤ N) → ∀ i : Fin n, x i = 0 → ℓ x ≠ i.castSucc) →
    (∀ x, (∀ j, x j ≤ N) → ∀ i : Fin n, x i = N → ℓ x ≤ i.castSucc) →
    ∃ b : Fin n → ℕ, ∃ π : Equiv.Perm (Fin n), (∀ i, b i + 1 ≤ N) ∧
      ∀ k : Fin (n + 1), ∃ j : Fin (n + 1), ℓ (kuhnVertex b π (j : ℕ)) = k

/-- The Sperner label of a boolean vector: the least direction labelled `true`,
or the last label if there is none. -/
def label {n : ℕ} (t : Fin n → Bool) : Fin (n + 1) :=
  if h : (Finset.univ.filter fun i => t i = true).Nonempty then
    ((Finset.univ.filter fun i => t i = true).min' h).castSucc
  else Fin.last n

theorem label_castSucc {n : ℕ} {t : Fin n → Bool} {i : Fin n} (h : label t = i.castSucc) :
    t i = true := by
  classical
  unfold label at h
  split_ifs at h with hne
  · have hmem := Finset.min'_mem _ hne
    have hEq : (Finset.univ.filter fun j => t j = true).min' hne = i := Fin.castSucc_injective n h
    rw [hEq] at hmem
    simpa using hmem
  · exact absurd h (Fin.castSucc_lt_last i).ne'

theorem label_le {n : ℕ} {t : Fin n → Bool} {i : Fin n} (h : t i = true) :
    label t ≤ i.castSucc := by
  classical
  have hmem : i ∈ (Finset.univ.filter fun j => t j = true) := by simp [h]
  unfold label
  rw [dif_pos ⟨i, hmem⟩]
  exact Fin.castSucc_le_castSucc_iff.mpr (Finset.min'_le _ i hmem)

theorem label_last {n : ℕ} {t : Fin n → Bool} (h : label t = Fin.last n) (i : Fin n) :
    t i = false := by
  classical
  unfold label at h
  split_ifs at h with hne
  · exact absurd h (Fin.castSucc_lt_last _).ne
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
    have hnm : i ∉ (Finset.univ.filter fun j => t j = true) := by rw [hempty]; simp
    simpa using hnm

/-- The cubical form follows from the Kuhn form. -/
theorem cubicalSperner_of_kuhnSperner (n : ℕ) (hK : KuhnSperner n) : CubicalSperner n := by
  intro N hN L hlow hhigh
  set ℓ : (Fin n → ℕ) → Fin (n + 1) := fun x => label (L x) with hℓ
  have hface0 : ∀ x, (∀ j, x j ≤ N) → ∀ i : Fin n, x i = 0 → ℓ x ≠ i.castSucc := by
    intro x hx i hi hcon
    have := label_castSucc hcon
    rw [hlow x hx i hi] at this
    simp at this
  have hfaceN : ∀ x, (∀ j, x j ≤ N) → ∀ i : Fin n, x i = N → ℓ x ≤ i.castSucc := by
    intro x hx i hi
    exact label_le (hhigh x hx i hi)
  obtain ⟨b, π, hb, hfull⟩ := hK N hN ℓ hface0 hfaceN
  refine ⟨b, hb, fun i => ⟨?_, ?_⟩⟩
  · obtain ⟨j, hj⟩ := hfull i.castSucc
    refine ⟨fun m => decide ((π.symm m : ℕ) < (j : ℕ)), ?_⟩
    rw [← kuhnVertex_eq_corner]
    exact label_castSucc hj
  · obtain ⟨j, hj⟩ := hfull (Fin.last n)
    refine ⟨fun m => decide ((π.symm m : ℕ) < (j : ℕ)), ?_⟩
    rw [← kuhnVertex_eq_corner]
    exact label_last hj i

/-- The one-dimensional case, proved outright: it is the discrete intermediate
value theorem, and needs no triangulation. -/
theorem cubicalSperner_one : CubicalSperner 1 := by
  intro N hN L hlow hhigh
  classical
  have hgrid : ∀ k : ℕ, k ≤ N → ∀ j : Fin 1, (fun _ : Fin 1 => k) j ≤ N := by
    intro k hk j; exact hk
  have hex : ∃ k, k ≤ N ∧ L (fun _ => k) 0 = true :=
    ⟨N, le_rfl, hhigh _ (hgrid N le_rfl) 0 rfl⟩
  classical
  let k₀ := Nat.find hex
  have hk₀ := Nat.find_spec hex
  have hk₀pos : k₀ ≠ 0 := by
    intro h
    have := hlow (fun _ => k₀) (hgrid k₀ hk₀.1) 0 (by simpa using h)
    rw [this] at hk₀
    simp at hk₀
  obtain ⟨c, hc⟩ : ∃ c, k₀ = c + 1 := ⟨k₀ - 1, by omega⟩
  have hcN : c + 1 ≤ N := hc ▸ hk₀.1
  have hcfalse : L (fun _ => c) 0 = false := by
    by_contra hne
    have : L (fun _ => c) 0 = true := by
      cases h : L (fun _ => c) 0 with
      | false => exact absurd h hne
      | true => rfl
    exact absurd ⟨by omega, this⟩ (Nat.find_min hex (by omega))
  refine ⟨fun _ => c, fun i => by simpa using hcN, fun i => ⟨⟨fun _ => true, ?_⟩, ⟨fun _ => false, ?_⟩⟩⟩
  · have : corner (fun _ : Fin 1 => c) (fun _ => true) = fun _ => k₀ := by
      funext m; simp [corner, hc]
    rw [this, Subsingleton.elim i 0]
    exact hk₀.2
  · have : corner (fun _ : Fin 1 => c) (fun _ => false) = fun _ => c := by
      funext m; simp [corner]
    rw [this, Subsingleton.elim i 0]
    exact hcfalse


/-- The whole chain: Sperner's lemma for the Kuhn triangulation gives
Poincaré–Miranda on `[-1,1]^n`. -/
theorem poincareMiranda_of_kuhnSperner {n : ℕ} (h : KuhnSperner n) : PoincareMiranda (Fin n) :=
  poincareMiranda_of_cubicalSperner n (cubicalSperner_of_kuhnSperner n h)

/-- Poincaré–Miranda on the line, proved outright. -/
theorem poincareMiranda_one : PoincareMiranda (Fin 1) :=
  poincareMiranda_of_cubicalSperner 1 cubicalSperner_one

end AFEquality.Cubical
