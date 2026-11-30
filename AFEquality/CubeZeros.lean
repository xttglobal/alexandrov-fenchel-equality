/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
import Mathlib.Order.Interval.Set.Pi

/-! Finite-cube Poincaré–Miranda dependency. The proof uses the Kuhn triangulation of the cube. -/

set_option autoImplicit false

namespace AFEquality.Cubical

open Set

/-- The closed cube `[-1,1]^ι`. -/
def cube (ι : Type*) : Set (ι → ℝ) := Icc (-1) 1

theorem mem_cube {ι : Type*} {x : ι → ℝ} : x ∈ cube ι ↔ ∀ i, x i ∈ Icc (-1 : ℝ) 1 :=
  ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

/-- The Poincaré–Miranda theorem on the cube indexed by `ι`, in the canonical
sign form of [Ku97]: each component is `≤ 0` on the lower face of its own
direction and `≥ 0` on the upper face. Mathlib has no Poincaré–Miranda, so it is
proved here: this file reduces it to `CubicalSperner`, and
`KuhnParity.lean` proves that. See `poincareMiranda_fin`. -/
def PoincareMiranda (ι : Type*) : Prop :=
  ∀ f : (ι → ℝ) → ι → ℝ, ContinuousOn f (cube ι) →
    (∀ i, ∀ x ∈ cube ι, x i = -1 → f x i ≤ 0) →
    (∀ i, ∀ x ∈ cube ι, x i = 1 → 0 ≤ f x i) →
    ∃ x ∈ cube ι, ∀ i, f x i = 0

/-- The vertices of a unit sub-cube of the `N`-grid: `δ` picks, in each
direction, the lower or the upper corner. -/
def corner {n : ℕ} (b : Fin n → ℕ) (δ : Fin n → Bool) : Fin n → ℕ :=
  fun i => b i + if δ i then 1 else 0

theorem corner_le {n N : ℕ} {b : Fin n → ℕ} (hb : ∀ i, b i + 1 ≤ N) (δ : Fin n → Bool)
    (i : Fin n) : corner b δ i ≤ N := by
  have h := hb i
  unfold corner
  split <;> omega

/-- **The cubical Sperner lemma**, the finite combinatorial core of
Poincaré–Miranda. A labelling of the grid `{0,…,N}^n` by `n` booleans whose
`i`-th label is forced `false` on the face `x i = 0` and `true` on the face
`x i = N` has a unit sub-cube on whose `2^n` vertices every one of the `n`
labels takes both values. No analysis appears in the statement. -/
def CubicalSperner (n : ℕ) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ L : (Fin n → ℕ) → Fin n → Bool,
    (∀ x, (∀ j, x j ≤ N) → ∀ i, x i = 0 → L x i = false) →
    (∀ x, (∀ j, x j ≤ N) → ∀ i, x i = N → L x i = true) →
    ∃ b : Fin n → ℕ, (∀ i, b i + 1 ≤ N) ∧
      ∀ i, (∃ δ, L (corner b δ) i = true) ∧ (∃ δ, L (corner b δ) i = false)

/-- A grid point of the `N`-fold subdivision, as a point of the cube. -/
noncomputable def embed {n : ℕ} (N : ℕ) (x : Fin n → ℕ) : Fin n → ℝ :=
  fun i => -1 + 2 * (x i : ℝ) / N

theorem embed_mem {n N : ℕ} (hN : 0 < N) {x : Fin n → ℕ} (hx : ∀ i, x i ≤ N) :
    embed N x ∈ cube (Fin n) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine mem_cube.mpr fun i => ⟨?_, ?_⟩
  · have : (0 : ℝ) ≤ 2 * (x i : ℝ) / N := by positivity
    simp only [embed]
    linarith
  · have hxi : (x i : ℝ) ≤ N := by exact_mod_cast hx i
    have : 2 * (x i : ℝ) / N ≤ 2 := by
      rw [div_le_iff₀ hN']
      linarith
    simp only [embed]
    linarith

theorem embed_apply {n N : ℕ} (x : Fin n → ℕ) (i : Fin n) :
    embed N x i = -1 + 2 * (x i : ℝ) / N := rfl

theorem embed_corner_sub {n N : ℕ} (b : Fin n → ℕ) (δ : Fin n → Bool) (i : Fin n) :
    embed N (corner b δ) i - embed N b i = 2 * (if δ i then 1 else 0 : ℝ) / N := by
  simp only [embed_apply, corner]
  split <;> push_cast <;> ring

theorem embed_corner_dist {n N : ℕ} (b : Fin n → ℕ) (δ : Fin n → Bool) (i : Fin n) :
    |embed N (corner b δ) i - embed N b i| ≤ 2 / N := by
  rw [embed_corner_sub]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  split
  · rw [abs_of_nonneg (by positivity)]
    norm_num
  · simp
    positivity


open Filter Topology in
/-- **Poincaré–Miranda from the cubical Sperner lemma.** Label a grid point by
the sign of each component, forced on the two faces; a fully labelled unit
sub-cube then carries, in every direction, one vertex where that component is
`≥ 0` and one where it is `≤ 0`. As the mesh refines, the sub-cubes shrink to a
point, and continuity on the compact cube turns the two weak inequalities into an
equality. -/
theorem poincareMiranda_of_cubicalSperner (n : ℕ) (hS : CubicalSperner n) :
    PoincareMiranda (Fin n) := by
  classical
  intro f hf hlow hhigh
  set lab : ℕ → (Fin n → ℕ) → Fin n → Bool := fun m x i =>
    decide (0 < f (embed (m + 1) x) i) || decide (x i = m + 1) with hlab
  have hfalse : ∀ m (x : Fin n → ℕ), (∀ j, x j ≤ m + 1) → ∀ i, x i = 0 → lab m x i = false := by
    intro m x hx i hi
    have hface : embed (m + 1) x i = -1 := by simp [embed_apply, hi]
    have hle := hlow i _ (embed_mem (Nat.succ_pos m) hx) hface
    simp only [hlab, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
    exact ⟨hle, by omega⟩
  have htrue : ∀ m (x : Fin n → ℕ), (∀ j, x j ≤ m + 1) → ∀ i, x i = m + 1 → lab m x i = true := by
    intro m x hx i hi
    simp [hlab, hi]
  choose b hb hbc using fun m => hS (m + 1) (Nat.succ_pos m) (lab m) (hfalse m) (htrue m)
  choose dp hdp using fun m i => (hbc m i).1
  choose dm hdm using fun m i => (hbc m i).2
  have hble : ∀ m j, b m j ≤ m + 1 := fun m j => by have := hb m j; omega
  have hcmem : ∀ m (δ : Fin n → Bool), embed (m + 1) (corner (b m) δ) ∈ cube (Fin n) :=
    fun m δ => embed_mem (Nat.succ_pos m) fun j => corner_le (hb m) δ j
  have hpos : ∀ m i, 0 ≤ f (embed (m + 1) (corner (b m) (dp m i))) i := by
    intro m i
    have h := hdp m i
    simp only [hlab, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · linarith
    · have hface : embed (m + 1) (corner (b m) (dp m i)) i = 1 := by
        rw [embed_apply, h]
        have : ((m : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp
        norm_num
      exact hhigh i _ (hcmem m _) hface
  have hneg : ∀ m i, f (embed (m + 1) (corner (b m) (dm m i))) i ≤ 0 := by
    intro m i
    have h := hdm m i
    simp only [hlab, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at h
    exact h.1
  have hcube : IsCompact (cube (Fin n)) := by
    rw [cube, ← Set.pi_univ_Icc]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have hpmem : ∀ m, embed (m + 1) (b m) ∈ cube (Fin n) :=
    fun m => embed_mem (Nat.succ_pos m) (hble m)
  obtain ⟨z, hz, ψ, hψ, hconv⟩ := hcube.tendsto_subseq hpmem
  have hmesh : Tendsto (fun m => (2 : ℝ) / ((ψ m : ℝ) + 1)) atTop (𝓝 0) := by
    refine Tendsto.const_div_atTop ?_ 2
    exact tendsto_atTop_add_const_right _ 1
      (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop)
  have hshift : ∀ (d : ℕ → Fin n → Fin n → Bool) (i : Fin n),
      Tendsto (fun m => embed (ψ m + 1) (corner (b (ψ m)) (d (ψ m) i))) atTop (𝓝 z) := by
    intro d i
    rw [tendsto_pi_nhds]
    intro j
    have hcoord : ∀ m, embed (ψ m + 1) (corner (b (ψ m)) (d (ψ m) i)) j
        = embed (ψ m + 1) (b (ψ m)) j
          + 2 * (if d (ψ m) i j then 1 else 0 : ℝ) / ((ψ m : ℝ) + 1) := by
      intro m
      have h := embed_corner_sub (N := ψ m + 1) (b (ψ m)) (d (ψ m) i) j
      push_cast at h ⊢
      linarith
    simp only [hcoord]
    have h0 : Tendsto (fun m => embed (ψ m + 1) (b (ψ m)) j) atTop (𝓝 (z j)) :=
      (tendsto_pi_nhds.mp hconv) j
    have h1 : Tendsto
        (fun m => 2 * (if d (ψ m) i j then 1 else 0 : ℝ) / ((ψ m : ℝ) + 1)) atTop (𝓝 0) := by
      refine squeeze_zero (fun m => by positivity) (fun m => ?_) hmesh
      have hpos' : (0 : ℝ) < (ψ m : ℝ) + 1 := by positivity
      rw [div_le_div_iff_of_pos_right hpos']
      split <;> norm_num
    simpa using h0.add h1
  have hcontseq : ∀ (g : ℕ → (Fin n → ℝ)), (∀ m, g m ∈ cube (Fin n)) →
      Tendsto g atTop (𝓝 z) → ∀ i, Tendsto (fun m => f (g m) i) atTop (𝓝 (f z i)) := by
    intro g hgm hgc i
    have hcw : Tendsto f (𝓝[cube (Fin n)] z) (𝓝 (f z)) := hf z hz
    have h0 : Tendsto (fun m => f (g m)) atTop (𝓝 (f z)) :=
      hcw.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g hgc
        (Eventually.of_forall hgm))
    exact ((continuous_apply i).continuousAt.tendsto).comp h0
  refine ⟨z, hz, fun i => ?_⟩
  have h1 := hcontseq _ (fun m => hcmem (ψ m) (dp (ψ m) i)) (hshift dp i) i
  have h2 := hcontseq _ (fun m => hcmem (ψ m) (dm (ψ m) i)) (hshift dm i) i
  have hge : 0 ≤ f z i := ge_of_tendsto' h1 fun m => hpos (ψ m) i
  have hle : f z i ≤ 0 := le_of_tendsto' h2 fun m => hneg (ψ m) i
  linarith

end AFEquality.Cubical
