/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FacetInduction
import AFEquality.LinearImages
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The Euclidean subspace product formula, obtained by taking mixed differences on fibers. -/

noncomputable section
namespace AFEquality
namespace SubspaceProduct
open Set MeasureTheory
open scoped Pointwise NNReal

variable {n q r : ℕ}

/-- The body in ambient coordinates obtained from a body in the second factor. -/
def liftBody (e : Space n ≃ₗ[ℝ] Space q × Space r) : Body r → Body n :=
  linearImage (e.symm.toLinearMap.comp (LinearMap.inr ℝ _ _))

/-- Image in the first coordinate factor. -/
def projectBody (e : Space n ≃ₗ[ℝ] Space q × Space r) : Body n → Body q :=
  linearImage ((LinearMap.fst ℝ _ _).comp e.toLinearMap)

private def slice (e : Space n ≃ₗ[ℝ] Space q × Space r) (K : Body n) (y : Space q) :
    Set (Space r) := (Prod.mk y) ⁻¹' (e '' (K : Set _))

private theorem projected_mem (e : Space n ≃ₗ[ℝ] Space q × Space r) (K : Body n) (y : Space q) :
    y ∈ projectBody e K ↔ (slice e K y).Nonempty := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(e a).2, a, ha, Prod.ext rfl rfl⟩
  · rintro ⟨x, a, ha, he⟩
    exact ⟨a, ha, congrArg Prod.fst he⟩

private def sliceBody (e : Space n ≃ₗ[ℝ] Space q × Space r) (K : Body n) (y : Space q)
    (hy : y ∈ projectBody e K) : Body r := by
  have hc := K.isCompact.image e.toLinearMap.continuous_of_finiteDimensional
  refine ⟨slice e K y, ?_, ?_, (projected_mem e K y).mp hy⟩
  · intro a ha b hb s t hs ht hst
    have h := (K.convex.linear_image e.toLinearMap) ha hb hs ht hst
    simpa [slice, ← add_smul, hst] using h
  · apply (hc.image continuous_snd).of_isClosed_subset (hc.isClosed.preimage (Continuous.prodMk_right y))
    exact fun x hx => ⟨(y,x), hx, rfl⟩

private theorem mem_slice_add (e : Space n ≃ₗ[ℝ] Space q × Space r) (K : Body n) (A : Body r)
    (y : Space q) : slice e (K + liftBody e A) y = slice e K y + (A : Set _) := by
  ext x
  constructor
  · rintro ⟨_, ⟨k, hk, _, ⟨a, ha, rfl⟩, rfl⟩, he⟩
    change e (k + e.symm (0,a)) = (y,x) at he
    rw [map_add, e.apply_symm_apply] at he
    have h₁ : (e k).1 = y := by simpa using congrArg Prod.fst he
    exact ⟨(e k).2, ⟨k,hk,Prod.ext h₁ rfl⟩, a, ha, congrArg Prod.snd he⟩
  · rintro ⟨z, ⟨k, hk, he⟩, a, ha, rfl⟩
    refine ⟨k + e.symm (0,a), ⟨k,hk,_,⟨a,ha,rfl⟩,rfl⟩, ?_⟩
    rw [map_add, e.apply_symm_apply, he]
    simp

@[simp] theorem project_lift_add (e : Space n ≃ₗ[ℝ] Space q × Space r) (K : Body n) (A : Body r) :
    projectBody e (K + liftBody e A) = projectBody e K := by
  ext y
  change y ∈ projectBody e (K + liftBody e A) ↔ y ∈ projectBody e K
  rw [projected_mem, projected_mem, mem_slice_add]
  exact ⟨fun ⟨_,x,hx,_,_,_⟩ => ⟨x,hx⟩,fun h => h.add A.nonempty⟩

private theorem sliceBody_add (e : Space n ≃ₗ[ℝ] Space q × Space r) (K : Body n) (A : Body r)
    (y : Space q) (hy : y ∈ projectBody e (K+liftBody e A)) :
    sliceBody e (K+liftBody e A) y hy = sliceBody e K y (by simpa using hy) + A :=
  SetLike.coe_injective (mem_slice_add e K A y)

private def sliceDifference (e : Space n ≃ₗ[ℝ] Space q × Space r) (L : List (Body r)) (K : Body n)
    (y : Space q) : ℝ := by
  classical
  exact if hy : y ∈ projectBody e K then volumeDifferences L (sliceBody e K y hy) else 0

private theorem sliceDifference_cons (e : Space n ≃ₗ[ℝ] Space q × Space r)
    (L : List (Body r)) (A : Body r) (K : Body n) :
    sliceDifference e (A::L) K = fun y => sliceDifference e L (K + liftBody e A) y -
      sliceDifference e L K y := by
  classical
  funext y
  by_cases hy : y ∈ projectBody e (K+liftBody e A)
  · have hK : y ∈ projectBody e K := by simpa using hy
    simp [sliceDifference, hK, sliceBody_add, volumeDifferences, fwdDiff]
  · have hK : y ∉ projectBody e K := by simpa using hy
    simp [sliceDifference, hK]

private theorem sliceDifference_nil (e : Space n ≃ₗ[ℝ] Space q × Space r) (K : Body n) (y : Space q) :
    sliceDifference e [] K y = volume.real (slice e K y) := by
  classical
  by_cases hy : y ∈ projectBody e K
  · simp only [sliceDifference, dif_pos hy]
    rfl
  · have h := not_nonempty_iff_eq_empty.mp (hy ∘ (projected_mem e K y).mpr)
    simp [sliceDifference, hy, h]

private theorem slice_integral (e : Space n ≃ₗ[ℝ] Space q × Space r)
    (hv : ∀ T, volume (e '' T) = volume T) (K : Body n) :
    Integrable (sliceDifference e [] K) ∧ (∫ y, sliceDifference e [] K y) = bodyVolume K := by
  classical
  let T := e '' (K : Set _)
  have hc : IsCompact T := K.isCompact.image e.toLinearMap.continuous_of_finiteDimensional
  let f := T.indicator (1 : Space q × Space r → ℝ)
  have hf : Integrable f (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hc.measurableSet).mpr (integrableOn_const hc.measure_ne_top)
  have hslice : sliceDifference e [] K = fun y => ∫ x, f (y,x) := by
    funext y
    rw [sliceDifference_nil]
    have hm : MeasurableSet (slice e K y) := (hc.isClosed.preimage (Continuous.prodMk_right y)).measurableSet
    exact (integral_indicator_one (μ := volume) hm).symm
  rw [hslice]
  refine ⟨hf.integral_prod_left, ?_⟩
  rw [← integral_prod f hf, ← Measure.volume_eq_prod]
  change (∫ p, T.indicator 1 p) = _
  rw [integral_indicator_one hc.measurableSet]
  exact congrArg ENNReal.toReal (hv _)

private theorem differences_on_slices (e : Space n ≃ₗ[ℝ] Space q × Space r)
    (hv : ∀ T, volume (e '' T) = volume T) (L : List (Body r)) (K : Body n) :
    Integrable (sliceDifference e L K) ∧
      (∫ y, sliceDifference e L K y) = volumeDifferences (L.map (liftBody e)) K := by
  induction L generalizing K with
  | nil => exact slice_integral e hv K
  | cons A L ih =>
    rw [sliceDifference_cons]
    have h₁ := ih (K+liftBody e A)
    have h₂ := ih K
    exact ⟨h₁.1.sub h₂.1, (integral_sub h₁.1 h₂.1).trans (congrArg₂ (· - ·) h₁.2 h₂.2)⟩

/-- In top degree the complete volume difference is independent of the base body. -/
theorem full_differences (D : Fin r → Body r) (K : Body r) :
    volumeDifferences (List.ofFn D) K = (r.factorial : ℝ) * mixedVolume D := by
  cases r with
  | zero =>
    have hD : D = fun _ => K := funext fun i => i.elim0
    rw [hD, mixedVolume_self]
    simp [volumeDifferences]
  | succ m =>
    have hD := Fin.cons_self_tail D
    conv_lhs => rw [← hD, List.ofFn_cons]
    rw [volumeDifferences_base_of_area (mixedAreaMeasure_represents (Fin.tail D)), hD]

/-- All differences in the restricted factor leave only the volume of the projected body. -/
theorem restricted_differences (e : Space n ≃ₗ[ℝ] Space q × Space r)
    (hv : ∀ T, volume (e '' T) = volume T) (A : Fin r → Body r) (K : Body n) :
    volumeDifferences ((List.ofFn A).map (liftBody e)) K =
      ((r.factorial : ℝ) * mixedVolume A) * bodyVolume (projectBody e K) := by
  classical
  rw [← (differences_on_slices e hv (List.ofFn A) K).2]
  let P : Set (Space q) := projectBody e K
  have h : sliceDifference e (List.ofFn A) K = P.indicator (fun _ => (r.factorial : ℝ) * mixedVolume A) := by
    funext y
    by_cases hy : y ∈ projectBody e K <;> simp [sliceDifference, P, hy, full_differences]
  rw [h, integral_indicator_const _ (projectBody e K).isCompact.measurableSet]
  exact mul_comm _ _

/-- Any constant linear relation between intrinsic finite-difference tests lifts along the fibers.
Its residual coefficient is ordinary volume of the projected base. -/
theorem restricted_linear_relation {t : ℕ} (e : Space n ≃ₗ[ℝ] Space q × Space r)
    (hv : ∀ T, volume (e '' T) = volume T) (L : Fin t → List (Body r)) (w : Fin t → ℝ) (b : ℝ)
    (h : ∀ B : Body r, ∑ j, w j * volumeDifferences (L j) B = b) (K : Body n) :
    ∑ j, w j * volumeDifferences ((L j).map (liftBody e)) K = b * bodyVolume (projectBody e K) := by
  classical
  let P : Set (Space q) := projectBody e K
  let F := fun j y => w j * sliceDifference e (L j) K y
  have hi (j) : Integrable (F j) := ((differences_on_slices e hv (L j) K).1).const_mul _
  have he (j) : w j * volumeDifferences ((L j).map (liftBody e)) K = ∫ y, F j y := by
    rw [← (differences_on_slices e hv (L j) K).2, ← integral_const_mul]
  have hp : (fun y => ∑ j, F j y) = P.indicator (fun _ => b) := by
    funext y
    by_cases hy : y ∈ projectBody e K
    · simpa only [F,sliceDifference,dif_pos hy,P,indicator_of_mem (show y ∈ P from hy)] using h (sliceBody e K y hy)
    · simp [P,F,sliceDifference,hy]
  simp_rw [he]
  rw [← integral_finsetSum Finset.univ (fun j _ => hi j), hp,
    integral_indicator_const _ (projectBody e K).isCompact.measurableSet]
  exact mul_comm _ _

private theorem all_differences (e : Space n ≃ₗ[ℝ] Space q × Space r)
    (hv : ∀ T, volume (e '' T) = volume T) (A : Fin r → Body r) (B : List (Body n)) (K : Body n) :
    volumeDifferences (B ++ (List.ofFn A).map (liftBody e)) K =
      ((r.factorial : ℝ) * mixedVolume A) * volumeDifferences (B.map (projectBody e)) (projectBody e K) := by
  induction B generalizing K with
  | nil => exact restricted_differences e hv A K
  | cons b B ih =>
    change volumeDifferences (B ++ _) (K+b) - volumeDifferences (B ++ _) K = _
    rw [ih, ih, ← mul_sub]
    simp only [projectBody, linearImage_add]
    rfl

/-- The product formula for a volume-preserving splitting, with the last r slots in its second factor. -/
theorem mixedVolume_product (e : Space (q+r) ≃ₗ[ℝ] Space q × Space r)
    (hv : ∀ T, volume (e '' T) = volume T) (A : Fin r → Body r) (B : Fin q → Body (q+r)) :
    ((q+r).choose r : ℝ) * mixedVolume (Fin.append B (liftBody e ∘ A)) =
      mixedVolume A * mixedVolume (projectBody e ∘ B) := by
  have h := all_differences e hv A (List.ofFn B) 0
  simp only [List.map_ofFn, projectBody, linearImage_zero] at h
  have hfac : (((q+r).choose r : ℕ) : ℝ) * (q.factorial : ℝ) * (r.factorial : ℝ) =
      ((q+r).factorial : ℝ) := by exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial q r
  have hc : (((q+r).choose r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (Nat.le_add_left r q)).ne'
  unfold mixedVolume at h ⊢
  rw [List.ofFn_fin_append, h, ← hfac]
  field_simp
  rfl

end SubspaceProduct
end AFEquality
