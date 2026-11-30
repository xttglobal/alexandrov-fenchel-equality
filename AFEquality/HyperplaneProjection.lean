/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.HyperplaneSupport
import AFEquality.ThreeDimensionalSupport
import AFEquality.DirectionalSegmentProjection

/-! Projection onto the hyperplane of a touching cone.
A three-dimensional touching span for any chosen first reference in
dimension four therefore gives the lower support inclusion. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory Module Extrusion
open scoped RealInnerProductSpace NNReal

private theorem unit_normal_to_hyperplane {n : ℕ} (H : Submodule ℝ (Space n))
    (dim : finrank ℝ H+1=n) :
    ∃ w : Sphere n, ∀ z, z ∈ H ↔ ⟪z,w.val⟫=0 := by
  have card := H.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace,Fintype.card_fin] at card
  have one : finrank ℝ Hᗮ=1 := by omega
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show Hᗮ ≠ ⊥ by
    intro eq; rw [eq,finrank_bot] at one; omega)
  let w : Sphere n := ⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)])⟩
  have wn : w.val ≠ 0 := fun h => by simpa [h] using mem_sphere_zero_iff_norm.mp w.property
  have span : (ℝ ∙ w.val)=Hᗮ := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem ..).mpr (Hᗮ.smul_mem _ hx)) (by rw [one,finrank_span_singleton wn])
  refine ⟨w,fun z => ?_⟩
  have eq : (ℝ ∙ w.val)ᗮ = H := by rw [span,Submodule.orthogonal_orthogonal]
  rw [← eq,Submodule.mem_orthogonal_singleton_iff_inner_left]

private theorem projected_span_le {m : ℕ} (w : Sphere (m+2)) (T : Body (m+2))
    (v : Sphere (m+1)) (u : Sphere (m+2)) (eq : tangentEquator w v = u)
    (H : Submodule ℝ (Space (m+2))) (plane : ∀ z, z ∈ H ↔ ⟪z,w.val⟫=0) :
    finrank ℝ (Submodule.span ℝ (touchingCone (linearImage (tangentCoordinates w) T) v.val)) ≤
      finrank ℝ (H ⊓ Submodule.span ℝ (touchingCone T u.val) : Submodule ℝ (Space (m+2))) := by
  let R := rotateNormal w
  let J := R.symm.toLinearEquiv.toLinearMap.comp (insertZero (0 : Fin (m+2)))
  have inj : Function.Injective J := R.symm.injective.comp
    (show Function.LeftInverse (dropCoordinate 0) (insertZero (0 : Fin (m+2))) from drop_insertZero 0).injective
  let A := Submodule.span ℝ (touchingCone (linearImage (tangentCoordinates w) T) v.val)
  have base : R u.val=insertZero 0 v.val := by
    rw [← eq]
    exact R.apply_symm_apply _
  have sub : A.map J ≤ H ⊓ Submodule.span ℝ (touchingCone T u.val) := by
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    intro x hx
    have ortho : ⟪w.val,J x⟫=0 := by
      rw [← R.inner_map_map]
      change ⟪rotateNormal w w.val,R (R.symm (insertZero 0 x))⟫=0
      rw [rotateNormal_self,R.apply_symm_apply]
      simp [EuclideanSpace.inner_single_left,insertZero]
    refine ⟨(plane _).mpr ((real_inner_comm ..).trans ortho),Submodule.subset_span ?_⟩
    rw [tangent_body_as_coordinate_projection,touchingCone_project] at hx
    apply (Orthogonal.touchingCone_body R T u.val (J x)).mp
    rw [base]
    exact (show R (J x)=insertZero 0 x from R.apply_symm_apply _).symm ▸ hx
  exact (Submodule.equivMapOfInjective J inj A).finrank_eq.le.trans (Submodule.finrank_mono sub)

theorem hyperplane_support_of_projection {m : ℕ} (K : Body (m+2)) (C : Fin m → Body (m+2))
    (u : Sphere (m+2)) (ext : u ∈ extremeDirections (Fin.cons K C))
    (dim : finrank ℝ (Submodule.span ℝ (touchingCone K u.val))+1=m+2)
    (lower : ∀ w : Sphere (m+2), SchneiderFor (fun j => linearImage (tangentCoordinates w) (C j))) :
    u ∈ (mixedAreaMeasure (Fin.cons K C)).toMeasure.support := by
  classical
  let H := Submodule.span ℝ (touchingCone K u.val)
  obtain ⟨w,plane⟩ := unit_normal_to_hyperplane H dim
  apply support_at_touching_hyperplane K C u w plane
  have orth := (plane u.val).mp (Submodule.subset_span (mem_touchingCone K u.val))
  let R := rotateNormal w
  let z := dropCoordinate 0 (R u.val)
  have eq : insertZero 0 z = R u.val := insert_drop_of_zero _ _ (by
    change (normalCoordinates w u.val).1=0
    rw [normalCoordinates_fst,real_inner_comm,orth])
  let v : Sphere (m+1) := ⟨z,mem_sphere_zero_iff_norm.mpr (by
    rw [← norm_insertZero 0,eq,R.norm_map,mem_sphere_zero_iff_norm.mp u.property])⟩
  have base : tangentEquator w v = u := Subtype.ext (by
    change R.symm (insertZero 0 z)=u.val
    rw [eq,R.symm_apply_apply])
  let D (j : Fin m) := linearImage (tangentCoordinates w) (C j)
  have projected : v ∈ extremeDirections D := by
    intro I _
    let T := ∑ j ∈ I, C j
    let A : Fin (m+1) → Body (m+2) := Fin.cons K C
    let J := I.map (Fin.succEmb m)
    have miss : 0 ∉ J := by simp [J,Finset.mem_map,Fin.succ_ne_zero]
    have rank := ext (insert 0 J) (Finset.insert_nonempty ..)
    have sum : (∑ j ∈ insert 0 J, A j) = K+T := by rw [Finset.sum_insert miss,Finset.sum_map]; rfl
    change (insert 0 J).card ≤ finrank ℝ (Submodule.span ℝ (touchingCone (∑ j ∈ insert 0 J, A j) u.val))ᗮ at rank
    rw [sum,Finset.card_insert_of_notMem miss,Finset.card_map] at rank
    let S := Submodule.span ℝ (touchingCone (K+T) u.val)
    have amb := S.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace,Fintype.card_fin] at amb
    change I.card+1 ≤ finrank ℝ Sᗮ at rank
    have bound := projected_span_le w T v u base H plane
    change finrank ℝ (Submodule.span ℝ (touchingCone _ v.val)) ≤
      finrank ℝ (Submodule.span ℝ (touchingCone K u.val) ⊓ Submodule.span ℝ (touchingCone T u.val) : Submodule ℝ _) at bound
    rw [← span_touchingCone_add] at bound
    let P : Body (m+2) →+ Body (m+1) := ⟨⟨linearImage (tangentCoordinates w),by simp⟩,by simp⟩
    have sumD : (∑ j ∈ I, D j) = linearImage (tangentCoordinates w) T := (map_sum P C I).symm
    rw [sumD]
    have low := (Submodule.span ℝ (touchingCone (linearImage (tangentCoordinates w) T) v.val)).finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace,Fintype.card_fin] at low
    change finrank ℝ _ ≤ finrank ℝ S at bound
    omega
  obtain ⟨ν,rep,exactSupp⟩ := lower w
  have mem : v ∈ (mixedAreaMeasure D).toMeasure.support := by
    rw [(mixedAreaMeasure_represents D).unique rep,exactSupp]
    exact subset_closure projected
  rw [canonical_area_unitSegment,Measure.support_eq_forall_isOpen]
  intro U hu op
  rw [Measure.coe_nnreal_smul_apply,Measure.map_apply (continuous_tangentEquator w).measurable op.measurableSet]
  apply ENNReal.mul_pos_iff.mpr
  exact ⟨by positivity,(Measure.mem_support_iff_forall _).mp mem _
    ((op.preimage (continuous_tangentEquator w)).mem_nhds (show tangentEquator w v ∈ U from base.symm ▸ hu))⟩

theorem four_support_at_hyperplane (K : Body 4) (C : Fin 2 → Body 4) (u : Sphere 4)
    (ext : u ∈ extremeDirections (Fin.cons K C)) (rank : finrank ℝ (Submodule.span ℝ (touchingCone K u.val))=3) :
    u ∈ (mixedAreaMeasure (Fin.cons K C)).toMeasure.support :=
  hyperplane_support_of_projection K C u ext (congrArg (·+1) rank) (fun _ => schneider_three _)

end AFEquality
