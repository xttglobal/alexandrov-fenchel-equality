/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SettingLines
import Mathlib.Topology.Maps.Proper.Basic

/-! Compactness of directions and local stabilization of the coincident pair
for a triple of rank-one flats with uniform contact chords. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Set Module Filter Metric
open scoped Topology

def midpointFlat (f : Space 3 → ℝ) (x : Space 3) (u : Sphere 3) (r : ℝ) : Prop :=
  f (x+r • u.val)+f (x-r • u.val)=2*f x

private theorem closed_midpoint {f : Space 3 → ℝ} (hf : Continuous f) (r : ℝ) :
    IsClosed {p : Space 3 × Sphere 3 | midpointFlat f p.1 p.2 r} := by
  unfold midpointFlat
  apply isClosed_eq <;> fun_prop

/-- Degeneration of the direction along a sequence of common chords cannot
destroy a chord of fixed positive length in the limit. -/
theorem isClosed_common_chord {f g : Space 3 → ℝ} (hf : Continuous f) (hg : Continuous g) (r : ℝ) :
    IsClosed {x : Space 3 | ∃ u : Sphere 3, midpointFlat f x u r ∧ midpointFlat g x u r} := by
  let A (h : Space 3 → ℝ) := {z : Space 3 × Sphere 3 | midpointFlat h z.1 z.2 r}
  have eq : {x : Space 3 | ∃ u : Sphere 3, midpointFlat f x u r ∧ midpointFlat g x u r} =
      Prod.fst '' (A f ∩ A g) := by
    ext x
    exact ⟨fun ⟨u,h⟩ => ⟨(x,u),h,rfl⟩,fun ⟨⟨_,u⟩,h,rfl⟩ => ⟨u,h⟩⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ ((closed_midpoint hf r).inter (closed_midpoint hg r))

private theorem span_unit_eq {u : Sphere 3} {T : Submodule ℝ (Space 3)}
    (rank : finrank ℝ T=1) (mem : u.val ∈ T) : ℝ ∙ u.val = T := by
  have nz : u.val ≠ 0 := fun h => by simpa [h] using mem_sphere_zero_iff_norm.mp u.property
  exact Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr mem)
    (by rw [rank,finrank_span_singleton nz])

private theorem exists_unit_mem {T : Submodule ℝ (Space 3)} (rank : finrank ℝ T=1) :
    ∃ u : Sphere 3, u.val ∈ T := by
  obtain ⟨v,hv,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show T ≠ ⊥ by
    intro e
    have z : finrank ℝ T=0 := Submodule.finrank_eq_zero.mpr e
    omega)
  exact ⟨SubspaceProduct.unitDirection v nz,T.smul_mem _ hv⟩

/-- Continuity of the unoriented line field in the neighborhood sense:
every open set around the two base directions contains all unit flat
directions at sufficiently close points of the prescribed set. -/
theorem unit_flats_eventually_mem {E : Set (Space 3)} {a : Space 3} (ha : a ∈ E)
    {f : Space 3 → ℝ} (hf : Continuous f) {r : ℝ} (T : Space 3 → Submodule ℝ (Space 3))
    (chord : ∀ x ∈ E, ∀ u : Sphere 3, u.val ∈ T x ↔ midpointFlat f x u r)
    {O : Set (Sphere 3)} (op : IsOpen O) (base : ∀ u : Sphere 3, u.val ∈ T a → u ∈ O) :
    ∀ᶠ x in 𝓝 a, x ∈ E → ∀ u : Sphere 3, u.val ∈ T x → u ∈ O := by
  let bad := {z : Space 3 × Sphere 3 | midpointFlat f z.1 z.2 r} ∩ Prod.snd ⁻¹' Oᶜ
  have closed : IsClosed bad := (closed_midpoint hf r).inter (op.isClosed_compl.preimage continuous_snd)
  have absent : a ∈ (Prod.fst '' bad)ᶜ := by
    rintro ⟨⟨_,u⟩,⟨h,out⟩,rfl⟩
    exact out (base u ((chord _ ha u).mpr h))
  filter_upwards [(isClosedMap_fst_of_compactSpace _ closed).isOpen_compl.mem_nhds absent] with x hx he u hu
  by_contra out
  exact hx ⟨(x,u),⟨(chord x he u).mp hu,out⟩,rfl⟩

/-- If two rank-one flats differ at the base point, they still differ at nearby
points of the extreme set. The common uniform radius applies only on that set. -/
theorem eventually_distinct_flats {E : Set (Space 3)} {a : Space 3} (ha : a ∈ E)
    {f g : Space 3 → ℝ} (hf : Continuous f) (hg : Continuous g) {r : ℝ}
    (T S : Space 3 → Submodule ℝ (Space 3))
    (rt : ∀ x ∈ E, finrank ℝ (T x)=1) (rs : ∀ x ∈ E, finrank ℝ (S x)=1)
    (ft : ∀ x ∈ E, ∀ u : Sphere 3, u.val ∈ T x ↔ midpointFlat f x u r)
    (gs : ∀ x ∈ E, ∀ u : Sphere 3, u.val ∈ S x ↔ midpointFlat g x u r)
    (different : T a ≠ S a) : ∀ᶠ x in 𝓝 a, x ∈ E → T x ≠ S x := by
  have outside : a ∈ {x | ∃ u : Sphere 3, midpointFlat f x u r ∧ midpointFlat g x u r}ᶜ := by
    rintro ⟨u,ht,hs⟩
    exact different ((span_unit_eq (rt a ha) ((ft a ha u).mpr ht)).symm.trans
      (span_unit_eq (rs a ha) ((gs a ha u).mpr hs)))
  filter_upwards [(isClosed_common_chord hf hg r).isOpen_compl.mem_nhds outside] with x hx he eq
  obtain ⟨u,hu⟩ := exists_unit_mem (rt x he)
  exact hx ⟨u,(ft x he u).mp hu,(gs x he u).mp (eq ▸ hu)⟩

/-- In the labelling where entry 0 is odd at the base point, the pair 1,2
is fixed throughout a relative neighborhood once three distinct flats are excluded. -/
theorem fixed_pair_of_rank_one {E : Set (Space 3)} {a : Space 3} (ha : a ∈ E)
    (F : Fin 3 → Space 3 → ℝ) (hf : ∀ j, Continuous (F j)) {r : ℝ}
    (T : Fin 3 → Space 3 → Submodule ℝ (Space 3))
    (rank : ∀ j x, x ∈ E → finrank ℝ (T j x)=1)
    (chord : ∀ j x, x ∈ E → ∀ u : Sphere 3, u.val ∈ T j x ↔ midpointFlat (F j) x u r)
    (pair : ∀ x ∈ E, T 0 x = T 1 x ∨ T 0 x = T 2 x ∨ T 1 x = T 2 x)
    (first : T 0 a ≠ T 1 a) (second : T 0 a ≠ T 2 a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ E ∩ ball a ε, T 1 x = T 2 x ∧ T 0 x ≠ T 1 x := by
  have separate (j : Fin 3) (h : T 0 a ≠ T j a) := eventually_distinct_flats ha (hf 0) (hf j)
    (T 0) (T j) (rank 0) (rank j) (chord 0) (chord j) h
  obtain ⟨ε,pos,near⟩ := Metric.mem_nhds_iff.mp ((separate 1 first).and (separate 2 second))
  refine ⟨ε,pos,?_⟩
  rintro x ⟨hx,hb⟩
  obtain ⟨p,q⟩ := near hb
  exact ⟨((pair x hx).resolve_left (p hx)).resolve_left (q hx),p hx⟩

end AFEquality.RuledQuadric

