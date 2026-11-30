/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolytopeDirections
import AFEquality.FacetInduction
import AFEquality.ExtremeClassification
import AFEquality.DimensionLift

/-! Descending the lower support inclusion by embedding the reference bodies in a hyperplane
and adjoining a segment perpendicular to that hyperplane. -/

noncomputable section
namespace AFEquality.Extrusion
open Set MeasureTheory
open scoped RealInnerProductSpace NNReal Pointwise
variable {n m : ℕ}

def flatBody (i : Fin (n+1)) (K : Body n) : Body (n+1) :=
  ⟨insertZero i '' (K : Set (Space n)),K.convex.linear_image _,
    K.isCompact.image (insertZero i).continuous_of_finiteDimensional,K.nonempty.image _⟩

@[simp] theorem project_flatBody (i : Fin (n+1)) (K : Body n) : project i (flatBody i K) = K := by
  apply SetLike.coe_injective
  change dropCoordinate i '' (insertZero i '' (K : Set (Space n))) = _
  rw [image_image]
  simp [Function.comp_def,drop_insertZero]

def flatAdd (i : Fin (n+1)) : Body n →+ Body (n+1) where
  toFun := flatBody i
  map_zero' := SetLike.ext' (by change insertZero i '' {0} = {0}; simp)
  map_add' _ _ := SetLike.ext' (Set.image_add (insertZero i))

private theorem inner_flat_right (i : Fin (n+1)) (w : Space (n+1)) (x : Space n) :
    ⟪w,insertZero i x⟫ = ⟪dropCoordinate i w,x⟫ := by
  rw [real_inner_comm,inner_insertZero,real_inner_comm]

private theorem normal_drop_flat (i : Fin (n+1)) (K : Body n) (u : Space n) {w : Space (n+1)}
    (hw : w ∈ faceNormalCone (flatBody i K) (insertZero i u)) : dropCoordinate i w ∈ faceNormalCone K u := by
  rw [mem_faceNormalCone_iff] at hw ⊢
  intro x hx y hy
  have hface : insertZero i x ∈ exposedFace (flatBody i K) (insertZero i u) := by
    refine ⟨mem_image_of_mem _ hx.1,?_⟩
    rw [inner_insertZero,drop_insertZero,← h_project,project_flatBody,hx.2]
  simpa only [inner_flat_right] using hw _ hface _ (mem_image_of_mem _ hy)

private abbrev perpTouch (K : Body n) (u : Space n) := (Submodule.span ℝ (touchingCone K u))ᗮ

private theorem flat_tangent_le (i : Fin (n+1)) (K : Body n) (u : Space n) :
    (perpTouch K u).map (insertZero i) ≤ perpTouch (flatBody i K) (insertZero i u) := by
  rintro _ ⟨x,hx,rfl⟩
  have sub : Submodule.span ℝ (touchingCone (flatBody i K) (insertZero i u)) ≤
      (Submodule.span ℝ (touchingCone K u)).comap (dropCoordinate i) := by
    apply Submodule.span_le.mpr
    intro w hw
    obtain ⟨hh,t,ht,hn⟩ := (mem_touchingCone_iff _ _ _).mp hw
    apply Submodule.subset_span ((mem_touchingCone_iff _ _ _).mpr ⟨normal_drop_flat i K u hh,t,ht,?_⟩)
    simpa only [map_sub,map_smul,drop_insertZero] using normal_drop_flat i K u hn
  intro w hw
  rw [inner_flat_right]
  exact Submodule.inner_right_of_mem_orthogonal (sub hw) hx

private theorem axis_in_perp (i : Fin (n+1)) (u : Space n) :
    EuclideanSpace.single i (1:ℝ) ∈ perpTouch (axisSegment i 1) (insertZero i u) := by
  let e := EuclideanSpace.single i (1:ℝ)
  have he : e ∈ axisSegment i 1 := ⟨1,⟨zero_le_one,le_rfl⟩,one_smul _ _⟩
  have hz : (0 : Space (n+1)) ∈ axisSegment i 1 := ⟨0,⟨le_rfl,zero_le_one⟩,zero_smul _ _⟩
  have horth : ⟪insertZero i u,e⟫ = 0 := by simp [e,EuclideanSpace.inner_single_right,insertZero]
  have hmax : h (axisSegment i 1) (insertZero i u) = 0 := by
    have lower : ⟪insertZero i u,(0 : Space (n+1))⟫ ≤ h (axisSegment i 1) (insertZero i u) :=
      le_support (axisSegment i 1) (innerSL ℝ (insertZero i u)) hz
    apply le_antisymm _ (by simpa only [inner_zero_right] using lower)
    apply (support_le _ _).mpr
    rintro _ ⟨t,_,rfl⟩
    change ⟪insertZero i u,t • e⟫ ≤ 0
    rw [real_inner_smul_right,horth,mul_zero]
  have a : e ∈ exposedFace (axisSegment i 1) (insertZero i u) := ⟨he,horth.trans hmax.symm⟩
  have b : (0 : Space (n+1)) ∈ exposedFace (axisSegment i 1) (insertZero i u) := ⟨hz,by rw [inner_zero_right,hmax]⟩
  apply exposedFace_span_le_touching_orthogonal
  simpa only [vsub_eq_sub,sub_zero] using vsub_mem_vectorSpan ℝ a b

private theorem flat_tangent_eq (i : Fin (n+1)) (K : Body n) (u : Space n) :
    (perpTouch K u).map (insertZero i) = perpTouch (flatBody i K) (insertZero i u) := by
  apply le_antisymm (flat_tangent_le i K u)
  intro w hw
  let e := EuclideanSpace.single i (1:ℝ)
  have vanish (z : Space (n+1)) (hz : z ∈ flatBody i K) : ⟪e,z⟫ = 0 := by
    obtain ⟨x,_,rfl⟩ := hz
    simp [e,EuclideanSpace.inner_single_left,insertZero]
  have norm (s : ℝ) : s • e ∈ faceNormalCone (flatBody i K) (insertZero i u) := by
    rw [mem_faceNormalCone_iff]
    intro x hx y hy
    simp only [real_inner_smul_left,vanish _ hx.1,vanish _ hy,le_refl]
  have et : e ∈ Submodule.span ℝ (touchingCone (flatBody i K) (insertZero i u)) := by
    apply (mem_span_touchingCone_iff _ _ _).mpr
    exact ⟨0,le_rfl,by simpa using norm 1,by simpa using norm (-1)⟩
  have hwi := Submodule.inner_right_of_mem_orthogonal et hw
  have zero : w i = 0 := by simpa [e,EuclideanSpace.inner_single_left] using hwi
  refine ⟨dropCoordinate i w,?_,insert_drop_of_zero i w zero⟩
  have incl : Submodule.span ℝ (touchingCone K u) ≤
      (Submodule.span ℝ (touchingCone (flatBody i K) (insertZero i u))).comap (insertZero i) := by
    apply Submodule.span_le.mpr
    intro z hz
    rw [← project_flatBody i K,touchingCone_project] at hz
    exact Submodule.subset_span hz
  intro z hz
  rw [← inner_insertZero]
  exact Submodule.inner_right_of_mem_orthogonal (incl hz) hw

private theorem flat_ranks (i : Fin (n+1)) (K : Body n) (u : Space n) :
    Module.finrank ℝ (perpTouch K u) ≤ Module.finrank ℝ (perpTouch (flatBody i K) (insertZero i u)) ∧
    Module.finrank ℝ (perpTouch K u) <
      Module.finrank ℝ (perpTouch (axisSegment i 1+flatBody i K) (insertZero i u)) := by
  have inj : Function.Injective (insertZero i) := fun a b e =>
    by simpa only [drop_insertZero] using congrArg (dropCoordinate i) e
  have dim := (Submodule.equivMapOfInjective (insertZero i) inj (perpTouch K u)).finrank_eq
  rw [dim]
  refine ⟨Submodule.finrank_mono (flat_tangent_le i K u),Submodule.finrank_lt_finrank_of_lt ?_⟩
  let W := perpTouch (axisSegment i 1+flatBody i K) (insertZero i u)
  have ha : perpTouch (axisSegment i 1) (insertZero i u) ≤ W := by
    apply Submodule.orthogonal_le
    rw [span_touchingCone_add]
    exact inf_le_left
  have hb : perpTouch (flatBody i K) (insertZero i u) ≤ W := by
    apply Submodule.orthogonal_le
    rw [span_touchingCone_add]
    exact inf_le_right
  refine lt_of_le_of_ne ((flat_tangent_le i K u).trans hb) ?_
  intro equal
  have hei := ha (axis_in_perp i u)
  change EuclideanSpace.single i (1:ℝ) ∈ perpTouch (axisSegment i 1+flatBody i K) (insertZero i u) at hei
  rw [← equal] at hei
  obtain ⟨x,_,h⟩ := hei
  have contra := congrArg (fun z : Space (n+1) => z i) h
  simpa [insertZero] using contra

theorem extreme_equator_with_segment (C : Fin m → Body n) (i : Fin (n+1)) (u : Sphere n)
    (hu : u ∈ extremeDirections C) :
    equator i u ∈ extremeDirections (Fin.cons (axisSegment i 1) (flatBody i ∘ C)) := by
  classical
  let A : Fin (m+1) → Body (n+1) := Fin.cons (axisSegment i 1) (flatBody i ∘ C)
  intro I hI
  let J := Finset.univ.filter (fun j : Fin m => j.succ ∈ I)
  have d : J.card ≤ Module.finrank ℝ (perpTouch (∑ j ∈ J, C j) u.val) := by
    rcases J.eq_empty_or_nonempty with h | h
    · simp [h]
    · exact hu J h
  have sumJ : ∑ j ∈ J.map (Fin.succEmb m), A j = flatBody i (∑ j ∈ J, C j) := by
    rw [Finset.sum_map]
    exact (map_sum (flatAdd i) C J).symm
  obtain ⟨d₁,d₂⟩ := flat_ranks i (∑ j ∈ J, C j) u.val
  change I.card ≤ Module.finrank ℝ (perpTouch (∑ j ∈ I, A j) (insertZero i u.val))
  by_cases h : (0 : Fin (m+1)) ∈ I
  · have eq : I = insert 0 (J.map (Fin.succEmb m)) := by
      ext j
      exact Fin.cases (by simp [h]) (fun j => by simp [J,Finset.mem_map]) j
    have hn : (0 : Fin (m+1)) ∉ J.map (Fin.succEmb m) := by simp [Finset.mem_map]
    rw [eq,Finset.card_insert_of_notMem hn,Finset.card_map,Finset.sum_insert hn,sumJ]
    exact Nat.succ_le_of_lt (d.trans_lt d₂)
  · have eq : I = J.map (Fin.succEmb m) := by
      ext j
      exact Fin.cases (by simp [h,Finset.mem_map]) (fun j => by simp [J,Finset.mem_map]) j
    rw [eq,Finset.card_map,sumJ]
    exact d.trans d₁

theorem extreme_of_equatorial_segment (C : Fin m → Body n) (i : Fin (n+1)) (u : Sphere n)
    (hu : equator i u ∈ extremeDirections (Fin.cons (axisSegment i 1) (flatBody i ∘ C))) :
    u ∈ extremeDirections C := by
  let A : Fin (m+1) → Body (n+1) := Fin.cons (axisSegment i 1) (flatBody i ∘ C)
  intro J hJ
  let K := ∑ j ∈ J, C j
  have ds := hu (J.map (Fin.succEmb m)) hJ.map
  change (J.map _).card ≤ Module.finrank ℝ (perpTouch (∑ j ∈ J.map (Fin.succEmb m), A j)
    (insertZero i u.val)) at ds
  have ee : (∑ j ∈ J.map (Fin.succEmb m), A j) = flatBody i K := by
    rw [Finset.sum_map]
    exact (map_sum (flatAdd i) C J).symm
  have inj : Function.Injective (insertZero i) := fun a b e => by
    simpa only [drop_insertZero] using congrArg (dropCoordinate i) e
  rwa [Finset.card_map,ee,← flat_tangent_eq,← (Submodule.equivMapOfInjective
    (insertZero i) inj (perpTouch K u.val)).finrank_eq] at ds

private theorem equator_injective (i : Fin (n+1)) : Function.Injective (equator i) := by
  intro a b e
  apply Subtype.ext
  simpa only [equator,drop_insertZero] using congrArg (fun v : Sphere (n+1) => dropCoordinate i v.val) e

theorem support_equator_smul (i : Fin (n+1)) (μ : Measure (Sphere n)) (r : ℝ≥0) (hr : 0 < r) :
    (r • μ.map (equator i)).support = equator i '' μ.support := by
  let U := equator i '' μ.support
  have hclosed : IsClosed U := (Measure.isClosed_support.isCompact.image (continuous_equator i)).isClosed
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed hclosed
    change (r • μ.map (equator i)) Uᶜ = 0
    rw [Measure.coe_nnreal_smul_apply,Measure.map_apply (continuous_equator i).measurable
      hclosed.isOpen_compl.measurableSet]
    have hz : μ ((equator i) ⁻¹' Uᶜ) = 0 :=
      measure_mono_null (fun x hx h => hx (mem_image_of_mem _ h)) Measure.measure_compl_support
    rw [hz,mul_zero]
  · rintro _ ⟨u,hu,rfl⟩
    rw [Measure.support_eq_forall_isOpen]
    intro V hV hVo
    rw [Measure.coe_nnreal_smul_apply,Measure.map_apply (continuous_equator i).measurable hVo.measurableSet]
    exact ENNReal.mul_pos_iff.mpr ⟨by exact_mod_cast hr,
      (Measure.mem_support_iff_forall _).mp hu _ ((hVo.preimage (continuous_equator i)).mem_nhds hV)⟩

/-- Schneider's support identity descends one dimension by adjoining an axial segment.
The lower-dimensional integral representation suffices even for flat reference tuples. -/
theorem schneider_descends (higher : ∀ E : Fin (m+1) → Body (m+2), SchneiderFor E)
    (C : Fin m → Body (m+1)) (μ : Measure (Sphere (m+1))) (area : IsMixedAreaMeasure C μ) :
    SchneiderFor C := by
  let i : Fin (m+2) := 0
  let D := flatBody i ∘ C
  let A : Fin (m+1) → Body (m+2) := Fin.cons (axisSegment i 1) D
  have eC : project i ∘ D = C := funext fun j => project_flatBody i (C j)
  obtain ⟨ν,hν,hs⟩ := higher A
  have hproj : IsMixedAreaMeasure (project i ∘ D) μ := eC.symm ▸ area
  have he := hν.unique (areaMeasure_axisSegment i 1 D hproj)
  rw [he,support_equator_smul _ _ _ (by positivity)] at hs
  have hc : IsClosed (equator i '' closure (extremeDirections C)) :=
    (isClosed_closure.isCompact.image (continuous_equator i)).isClosed
  have back : closure (extremeDirections A) ⊆ equator i '' closure (extremeDirections C) := by
    apply closure_minimal _ hc
    intro v hv
    have hv' : v ∈ equator i '' μ.support := hs.symm ▸ subset_closure hv
    obtain ⟨u,_,rfl⟩ := hv'
    exact ⟨u,subset_closure (extreme_of_equatorial_segment C i u hv),rfl⟩
  refine ⟨μ,area,Subset.antisymm ?_ (closure_minimal ?_ Measure.isClosed_support)⟩
  · intro u hu
    have h := back (hs ▸ mem_image_of_mem (equator i) hu)
    exact (equator_injective i).mem_set_image.mp h
  · intro u hu
    have h : equator i u ∈ closure (extremeDirections A) := subset_closure (extreme_equator_with_segment C i u hu)
    rw [← hs] at h
    exact (equator_injective i).mem_set_image.mp h

theorem schneider_three_of_four (four : SchneiderFour) (C : Fin 2 → Body 3) : SchneiderFor C := by
  obtain ⟨μ,hμ⟩ := (existsUnique_mixedAreaMeasure _ C).exists
  exact schneider_descends four C μ hμ

theorem extreme_through_five_of_headlines (theoremC : SupportedClassification)
    (four : SchneiderFour) (five : BallSupportFive) : ExtremeClassificationThroughFive :=
  extreme_through_five_of_support_results theoremC (fun C => schneider_three_of_four four _) four five

end AFEquality.Extrusion
