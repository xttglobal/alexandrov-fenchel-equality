/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallPointFrame
import AFEquality.GapLengthRawChords
import AFEquality.LocalSupportConverse
import AFEquality.WallLeafIsometry

/-! Flats and planar extremality in an orthonormal chart based at an
arbitrary point. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module Extrusion Extrusion.WallLeaf
open scoped RealInnerProductSpace

theorem plane_flux_frame (x : Space 3) (H : Submodule ℝ (Space 3)) (dim : finrank ℝ H=2) :
    ∃ e : Space 3 ≃ᵃⁱ[ℝ] Space 3, e 0=x ∧
      ∀ v : Space 3, e.linearIsometryEquiv v ∈ H ↔ v 0=0 := by
  have card := H.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace,Fintype.card_fin] at card
  have rk : finrank ℝ Hᗮ=1 := by omega
  letI : Nontrivial Hᗮ := Module.nontrivial_of_finrank_pos (R:=ℝ) (by omega)
  obtain ⟨n,unit⟩ := exists_norm_eq Hᗮ (zero_le_one : (0:ℝ)≤1)
  let u : Sphere 3 := ⟨n.val,mem_sphere_zero_iff_norm.mpr unit⟩
  have nz : u.val≠0 := fun z => by simpa [z] using mem_sphere_zero_iff_norm.mp u.property
  have span : ℝ ∙ u.val=Hᗮ := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem ..).mpr n.property) (by rw [rk,finrank_span_singleton nz])
  let e := wallPointFrame x u
  refine ⟨e,wallPointFrame_zero ..,fun v => ?_⟩
  have orth : (ℝ ∙ u.val)ᗮ=H := by rw [span,Submodule.orthogonal_orthogonal]
  rw [← orth,Submodule.mem_orthogonal_singleton_iff_inner_left]
  have inner := e.linearIsometryEquiv.inner_map_map v normal
  rw [show e.linearIsometryEquiv normal=u.val from wallPointFrame_normal x u] at inner
  simpa [inner,normal,EuclideanSpace.inner_single_right]

/-- Pulling back by an affine chart preserves both endpoints of the
midpoint-flat test. The linear part may be a plane inclusion. -/
theorem plane_flux_flat_pull {m n : ℕ} (Ω : Set (Space n)) (f : Space n → ℝ)
    (e : Space m →ᵃ[ℝ] Space n) (z d : Space m) :
    d ∈ flatDirectionsOn (e ⁻¹' Ω) (f ∘ e) z ↔ e.linear d ∈ flatDirectionsOn Ω f (e z) := by
  have plus (v : Space m) : e (z+v)=e z+e.linear v := by
    simpa only [vadd_eq_add,add_comm] using e.map_vadd z v
  have minus (v : Space m) : e (z-v)=e z-e.linear v := by rw [sub_eq_add_neg,plus,map_neg,sub_eq_add_neg]
  simp only [flatDirectionsOn,mem_setOf_eq,mem_preimage,Function.comp_apply,plus,minus,map_smul]

/-- The pointwise rank condition of the planar positive-mass bound, for the two
partner lines, follows from their distinctness after restricting them to a plane. -/
theorem plane_flux_extreme_pair {Ω : Set (Space 3)} {f : Fin 2 → Space 3 → ℝ}
    (op : IsOpen Ω) (cv : ∀ j, ConvexOn ℝ Ω (f j)) (e : Space 2 →ᵃ[ℝ] Space 3)
    (inj : Function.Injective e.linear) {z : Space 2} (zd : e z ∈ Ω)
    (one : ∀ j, finrank ℝ (gapFlatSpace Ω (f j) (e z) ⊓ LinearMap.range e.linear : Submodule ℝ _) ≤ 1)
    (dis : ∀ v ∈ LinearMap.range e.linear, v ∈ gapFlatSpace Ω (f 0) (e z) →
      v ∈ gapFlatSpace Ω (f 1) (e z) → v=0) :
    ∀ I : Finset (Fin 2), I.Nonempty →
      finrank ℝ (Submodule.span ℝ (flatDirectionsOn (e ⁻¹' Ω) (∑ j ∈ I, f j ∘ e) z)) + I.card ≤ 2 := by
  let U := e ⁻¹' Ω
  let g (j : Fin 2) := f j ∘ e
  have ou : IsOpen U := op.preimage e.continuous_of_finiteDimensional
  have cg (j) : ConvexOn ℝ U (g j) := (cv j).comp_affineMap e
  let Q (j : Fin 2) := gapFlatSpace Ω (f j) (e z) ⊓ LinearMap.range e.linear
  intro I ne
  let S := Submodule.span ℝ (flatDirectionsOn U (∑ j ∈ I,g j) z)
  have constraint (j) (hj : j∈I) : S.map e.linear ≤ Q j := by
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    intro v hv
    have single := (flatDirectionsOn_sum ou (cg 0).1 zd g cg I v).mp hv j hj
    exact ⟨Submodule.subset_span ((plane_flux_flat_pull Ω (f j) e z v).mp single),LinearMap.mem_range_self _ v⟩
  change finrank ℝ S+I.card≤2
  by_cases both : (0:Fin 2)∈I ∧ (1:Fin 2)∈I
  · have bot : S=⊥ := by
      apply le_antisymm _ bot_le
      intro v hv
      have mem : e.linear v ∈ S.map e.linear := Submodule.mem_map_of_mem hv
      exact inj (by rw [map_zero]; exact dis _ (LinearMap.mem_range_self _ v) (constraint 0 both.1 mem).1 (constraint 1 both.2 mem).1)
    rw [bot,finrank_bot,zero_add]
    exact I.card_le_univ.trans_eq (Fintype.card_fin 2)
  · obtain ⟨j,hj⟩ := ne
    have b := Submodule.finrank_mono (constraint j hj)
    have br : finrank ℝ S ≤ 1 := (Submodule.equivMapOfInjective e.linear inj S).finrank_eq.le.trans (b.trans (one j))
    have card : I.card < 2 := by
      apply lt_of_le_of_ne (I.card_le_univ.trans_eq (Fintype.card_fin 2))
      intro eq
      have all : I=Finset.univ := Finset.eq_univ_of_card I (eq.trans (Fintype.card_fin 2).symm)
      exact both (by simp [all])
    omega

end AFEquality.Parabolic
