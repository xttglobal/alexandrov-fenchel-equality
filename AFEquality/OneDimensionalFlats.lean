/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.HyperplaneProjection
import AFEquality.RaySupport
import AFEquality.LocalSupportConverse
import AFEquality.BlockPresentations

/-! At an extreme point of a null triple each entry has precisely one flat
direction, and the three direction spaces have trivial intersection. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory Module Extrusion

theorem rank_two_of_extreme_outside (C : Fin 3 → Body 4) (u : Sphere 4)
    (ext : u ∈ extremeDirections C) (out : u ∉ (mixedAreaMeasure C).toMeasure.support) (j : Fin 3) :
    finrank ℝ (Submodule.span ℝ (touchingCone (C j) u.val))=2 := by
  let e := Equiv.swap (0 : Fin 3) j
  let D (k : Fin 2) := C (e k.succ)
  let K := C j
  have same : C ∘ e = Fin.cons K D := by
    funext k
    refine Fin.cases ?_ (fun _ => rfl) k
    simp [e,K]
  have ext' := extreme_is_subtuple C e.toEmbedding ext
  change u ∈ extremeDirections (C ∘ e) at ext'
  rw [same] at ext'
  have eq := SubspaceProduct.mixedArea_list_perm (C ∘ e) C (e.ofFn_comp_perm C)
  rw [same] at eq
  have absent : u ∉ (mixedAreaMeasure (Fin.cons K D)).toMeasure.support := by rwa [eq]
  let T := Submodule.span ℝ (touchingCone K u.val)
  have pos : 0 < finrank ℝ T := by
    by_contra! h
    have bot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    have mem : u.val ∈ T := Submodule.subset_span (mem_touchingCone K u.val)
    have zero := (Submodule.mem_bot ℝ).mp (bot ▸ mem)
    simpa [zero] using mem_sphere_zero_iff_norm.mp u.property
  have h := ext {j} (Finset.singleton_nonempty j)
  change ({j} : Finset (Fin 3)).card ≤ finrank ℝ
    (Submodule.span ℝ (touchingCone (∑ k ∈ ({j} : Finset (Fin 3)), C k) u.val))ᗮ at h
  rw [Finset.card_singleton,Finset.sum_singleton] at h
  change 1 ≤ finrank ℝ Tᗮ at h
  have dim := T.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace,Fintype.card_fin] at dim
  have not1 : finrank ℝ T ≠ 1 := fun h => absent (four_support_at_ray K D u h ext')
  have not3 : finrank ℝ T ≠ 3 := fun h => absent (four_support_at_hyperplane K D u ext' h)
  change finrank ℝ T = 2
  omega

theorem flat_lines_of_null_extreme {Ω D : Set (Space 3)} (ho : IsOpen Ω) (hd : IsOpen D)
    (comp : IsCompact (closure D)) (inc : closure D ⊆ Ω) (f : Fin 3 → Space 3 → ℝ)
    (hf : ∀ j, ConvexOn ℝ Ω (f j)) {x : Space 3} (hx : x ∈ D)
    (ext : ∀ I : Finset (Fin 3), I.Nonempty →
      finrank ℝ (Submodule.span ℝ (flatDirectionsOn Ω (∑ j ∈ I, f j) x)) + I.card ≤ 3)
    (zero : mixedMongeAmpereMass Ω D f=0) :
    (∀ j, finrank ℝ (Submodule.span ℝ (flatDirectionsOn Ω (f j) x))=1) ∧
      (∀ d, (∀ j, d ∈ flatDirectionsOn Ω (f j) x) → d=0) := by
  constructor
  · intro j
    by_contra rank
    apply zero.not_gt
    apply mixedMass_pos_of_local_support (m := 2) id ho hd comp inc f hf hx ext
    intro i B flats dir
    by_contra outside
    have two := rank_two_of_extreme_outside (B ∘ id) (gnomonic i x) dir outside j
    have body : finrank ℝ (Submodule.span ℝ (touchingCone (B j) (chartVector i x)))=2 := by
      change finrank ℝ (Submodule.span ℝ (touchingCone (B j) (‖chartVector i x‖⁻¹ • chartVector i x)))=2 at two
      rwa [span_touchingCone_pos_scale _ _ (chartVector_inv_pos i x)] at two
    have dim := chart_flat_finrank i (B j) x
    have flat := flats j
    rw [flatDirectionsOn_univ] at flat
    change symmetricFlatDirections (chartFunction i (B j)) x = flatDirectionsOn Ω (f j) x at flat
    rw [body,flat] at dim
    exact rank (Nat.succ.inj dim)
  · intro d each
    let S := Submodule.span ℝ (flatDirectionsOn Ω (∑ j, f j) x)
    have dim := ext Finset.univ Finset.univ_nonempty
    change finrank ℝ S + Finset.univ.card ≤ 3 at dim
    simp only [Finset.card_univ,Fintype.card_fin] at dim
    have bot : S=⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have mem : d ∈ S := Submodule.subset_span ((flatDirectionsOn_sum ho (hf 0).1 (inc (subset_closure hx))
      f hf Finset.univ d).mpr (fun j _ => each j))
    exact (Submodule.mem_bot ℝ).mp (bot ▸ mem)

end AFEquality
