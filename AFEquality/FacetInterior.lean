/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SimpleSupportFan
import AFEquality.FacetChart

noncomputable section
namespace AFEquality.FacetMatrix
open Set Filter
open scoped Topology RealInnerProductSpace

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A tight halfspace in a simple presentation has a point where every other
halfspace is strict. -/
theorem exists_relative_interior_point (K : Body m) (u : ι → Space m) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion u b)
    (simple : ∀ x ∈ (K : Set (Space m)).extremePoints ℝ,
      Function.Surjective (fun y : Space m => fun i : activeSet u b x => ⟪u i,y⟫))
    (i : ι) (tight : h K (u i) = b i) :
    ∃ y : Space m, ⟪u i,y⟫ = b i ∧ ∀ j, j ≠ i → ⟪u j,y⟫ < b j := by
  classical
  have F := isExposed_exposedFace K (u i)
  obtain ⟨x,hx⟩ := (F.isCompact K.isCompact).extremePoints_nonempty (exposedFace_nonempty K (u i))
  let I := activeSet u b x
  have xi := hx.1.2.trans tight
  obtain ⟨d,hd⟩ := simple x (F.isExtreme.extremePoints_subset_extremePoints hx)
    (fun j : I => if j.val=i then 0 else -1)
  have active (j : ι) (hj : ⟪u j,x⟫ = b j) :
      ⟪u j,d⟫ = (if j=i then 0 else -1) :=
    congrFun hd ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  have ev (j : ι) : ∀ᶠ t : ℝ in 𝓝[>] 0, j ≠ i → ⟪u j,x+t • d⟫ < b j := by
    by_cases hj : ⟪u j,x⟫ = b j
    · filter_upwards [self_mem_nhdsWithin] with t ht hji
      rw [inner_add_right,real_inner_smul_right,hj,active j hj,if_neg hji]
      change 0 < t at ht
      linarith
    · have lt : ⟪u j,x⟫ < b j := lt_of_le_of_ne ((he ▸ hx.1.1 : x ∈ supportRegion u b) j) hj
      have eh : ∀ᶠ t : ℝ in 𝓝 0, ⟪u j,x+t • d⟫ < b j :=
        (isOpen_lt (show Continuous (fun t : ℝ => ⟪u j,x+t • d⟫) by fun_prop) continuous_const).mem_nhds
          (show (0:ℝ) ∈ _ by simpa using lt)
      have eh' : ∀ᶠ t : ℝ in 𝓝[>] 0, ⟪u j,x+t • d⟫ < b j := nhdsWithin_le_nhds eh
      exact eh'.mono fun _ ht _ => ht
  obtain ⟨t,ht⟩ := (eventually_all.2 ev).exists
  exact ⟨x+t • d, by rw [inner_add_right,real_inner_smul_right,xi,active i xi,if_pos rfl,mul_zero,add_zero],ht⟩

/-- The tangential chart of every tight facet of a simple halfspace
presentation contains an open set in its full tangential Euclidean space. -/
theorem projectedFace_interior_of_simple (K : Body (m+1)) (u : ι → Sphere (m+1)) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion (fun j => (u j).val) b)
    (simple : ∀ x ∈ (K : Set (Space (m+1))).extremePoints ℝ,
      Function.Surjective (fun y : Space (m+1) => fun i : activeSet (fun j => (u j).val) b x => ⟪(u i).val,y⟫))
    (i : ι) (tight : h K (u i).val = b i) :
    (interior (projectedFace K (u i) : Set (Space m))).Nonempty := by
  obtain ⟨x,xi,strict⟩ := exists_relative_interior_point K _ b he simple i tight
  let J : Space m →ₗ[ℝ] Space (m+1) :=
    { toFun := fun z => WithLp.toLp 2 (Fin.cons 0 (fun k => z k))
      map_add' := fun z w => by ext k; refine Fin.cases ?_ (fun j => ?_) k <;> simp
      map_smul' := fun c z => by ext k; refine Fin.cases ?_ (fun j => ?_) k <;> simp }
  let L := (rotateNormal (u i)).symm.toLinearEquiv.toLinearMap.comp J
  have first (z : Space m) : ⟪(u i).val,L z⟫ = 0 := by
    rw [← normalCoordinates_fst]
    change ((rotateNormal (u i)) ((rotateNormal (u i)).symm (J z))) 0 = 0
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  have last (z : Space m) : tangentCoordinates (u i) (L z) = z := by
    change WithLp.toLp 2 (fun k => ((rotateNormal (u i)) ((rotateNormal (u i)).symm (J z))) (Fin.succAbove 0 k)) = z
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext k
    simp [J,Fin.zero_succAbove]
  let z := tangentCoordinates (u i) x
  let Y := fun w : Space m => x + L (w-z)
  have cY : Continuous Y := continuous_const.add (L.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
  have base : Y z = x := by simp [Y]
  have ev (j : ι) : ∀ᶠ w in 𝓝 z, ⟪(u j).val,Y w⟫ ≤ b j := by
    by_cases hj : j=i
    · subst j
      exact Eventually.of_forall fun w => by dsimp [Y]; rw [inner_add_right, first,add_zero,xi]
    · have start : ⟪(u j).val,Y z⟫ < b j := base ▸ strict j hj
      have eh : ∀ᶠ w in 𝓝 z, ⟪(u j).val,Y w⟫ < b j :=
        (isOpen_lt (show Continuous (fun w => ⟪(u j).val,Y w⟫) from continuous_const.inner cY) continuous_const).mem_nhds start
      exact eh.mono fun _ hw => le_of_lt hw
  refine ⟨z,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [eventually_all.2 ev] with w hw
  rw [coe_projectedFace_eq_image_tangentCoordinates]
  have mem : Y w ∈ (K : Set _) := by rw [he]; exact hw
  refine ⟨Y w,⟨mem,?_⟩,?_⟩
  · dsimp only [Y]
    rw [inner_add_right,first,add_zero,xi,tight]
  · dsimp only [Y]
    rw [map_add,last]
    change z+(w-z)=w
    abel

end AFEquality.FacetMatrix
