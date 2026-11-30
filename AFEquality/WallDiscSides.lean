/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallDiscFrame

/-! Full chords of a sphere-generated wall, expressed as closed affine
lines in the ambient chart. Everywhere a line meets the small central
ball its points lie in the wall flat. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module Filter
open scoped RealInnerProductSpace Topology

/-- At most two closed affine lines per wall flat. The near-center part
of each line is contained in the flat, including the neighborhood beyond
the two sides of every smaller boundary segment. -/
theorem WallDiscFrame.actual_sides {P : AffineSubspace ℝ (Space 3)} [Nonempty P] {R : ℝ}
    (frame : WallDiscFrame P R) {C : Set (Space 3)} (cv : Convex ℝ C) (comp : IsCompact C)
    (ne : C.Nonempty) (span : affineSpan ℝ C=P) (gen : C=convexHull ℝ (C ∩ sphere 0 R)) :
    ∃ (n : ℕ) (L : Fin n → Set (Space 3)), n ≤ 2 ∧ (∀ j, IsClosed (L j)) ∧
      (∀ j, ∀ x ∈ L j, ∀ y ∈ L j, ∀ t : ℝ, AffineMap.lineMap x y t ∈ L j) ∧
      (∀ j, L j ∩ ball 0 (R/4) ⊆ C) ∧ (∀ j, C ∩ L j ⊆ intrinsicFrontier ℝ C) ∧
      ∀ x ∈ intrinsicFrontier ℝ C, ‖x‖ < R/4 → ∃ j, x ∈ L j := by
  classical
  obtain ⟨K,Kset,interiorK,hull⟩ := frame.pullback_body cv comp ne span gen
  obtain ⟨I,card,full,cover⟩ := two_full_chords_cover K interiorK hull
  let l := P.subtype.comp frame.chart.toAffineMap
  let e := frame.chart.toContinuousAffineEquiv.toHomeomorph
  let A (j : I) : Set (Space 2) := {x | ⟪(j : Space 2),x⟫=h K j}
  let B (j : I) := l '' A j
  have closed (j : I) : IsClosed (B j) := by
    have ca : IsClosed (A j) := isClosed_eq (innerSL ℝ (j : Space 2)).continuous continuous_const
    have cb := P.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isClosedMap _ (e.isClosedMap _ ca)
    rw [image_image] at cb
    exact cb
  let b := Fintype.equivFin I
  refine ⟨_,B ∘ b.symm,by simpa using card,fun j => closed _,?_,?_,?_,?_⟩
  · rintro j _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ t
    refine ⟨AffineMap.lineMap x y t,?_,l.apply_lineMap ..⟩
    change ⟪(b.symm j : Space 2),AffineMap.lineMap x y t⟫=h K (b.symm j)
    change ⟪(b.symm j : Space 2),x⟫=_ at hx
    change ⟪(b.symm j : Space 2),y⟫=_ at hy
    rw [AffineMap.lineMap_apply_module,inner_add_right,real_inner_smul_right,real_inner_smul_right,hx,hy]
    ring
  · intro j x hx
    obtain ⟨z,hz,rfl⟩ := hx.1
    have h := frame.small_chart z (mem_ball_zero_iff.mp hx.2)
    have ch := full _ (b.symm j).property
    have mem := closed_disk_section_mem K.convex ch.unit ch.face (by linarith : ‖z‖ ≤ 1) hz
    change z ∈ l ⁻¹' C
    rwa [← Kset]
  · intro j x hx
    obtain ⟨z,hz,rfl⟩ := hx.2
    let n : Space 2 := b.symm j
    have ch := full _ (b.symm j).property
    have level : ⟪n,z⟫=h K n := hz
    have hit : z ∈ K := (congrArg (fun S : Set (Space 2) => z ∈ S) Kset).mpr hx.1
    have outside : z ∉ interior (K : Set (Space 2)) := by
      intro hi
      have c : Continuous (fun t : ℝ => z+t • n) := by fun_prop
      have ht : Tendsto (fun t : ℝ => z+t • n) (𝓝[>] 0) (𝓝 z) := by
        simpa using ((c.tendsto 0).mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
      have gt : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
      obtain ⟨t,pos,inK⟩ := (gt.and (ht.eventually (mem_interior_iff_mem_nhds.mp hi))).exists
      have upper := ch.bound _ inK
      change ⟪n,z+t • n⟫ ≤ h K n at upper
      rw [inner_add_right,real_inner_smul_right,inner_self_eq_one_of_norm_eq_one ch.unit,level,mul_one] at upper
      linarith
    have fr : z ∈ frontier (K : Set (Space 2)) := ⟨subset_closure hit,outside⟩
    rw [Kset] at fr
    change z ∈ frontier (e ⁻¹' (Subtype.val ⁻¹' C : Set P)) at fr
    rw [← e.preimage_frontier] at fr
    subst P
    exact mem_intrinsicFrontier.mpr ⟨_,fr,rfl⟩
  · rintro x hx near
    have physical : ∃ y : P, y ∈ frontier (Subtype.val ⁻¹' C) ∧ (y : Space 3)=x := by
      subst P
      exact mem_intrinsicFrontier.mp hx
    obtain ⟨y,hy,rfl⟩ := physical
    let z := frame.chart.symm y
    have eq : frame.chart z=y := frame.chart.apply_symm_apply y
    have bd : z ∈ frontier (K : Set (Space 2)) := by
      rw [Kset]
      change z ∈ frontier (e ⁻¹' (Subtype.val ⁻¹' C : Set P))
      rw [← e.preimage_frontier]
      change frame.chart z ∈ frontier (Subtype.val ⁻¹' C : Set P)
      rwa [eq]
    have size := frame.small_chart z (eq.symm ▸ near)
    obtain ⟨j,hj,inA⟩ := cover z bd size
    refine ⟨b ⟨j,hj⟩,?_⟩
    change (y : Space 3) ∈ B (b.symm (b ⟨j,hj⟩))
    rw [b.symm_apply_apply]
    exact ⟨z,inA,congrArg Subtype.val eq⟩

end AFEquality.Parabolic
