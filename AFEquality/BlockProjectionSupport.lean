/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BlockProjectionFactors
import AFEquality.IntrinsicBlockRigidity

/-! Recovering normalized projected components on the support of a rough intrinsic block. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory Filter
open scoped RealInnerProductSpace NNReal
variable {q m : ℕ}

/-- A function vanishing on the intrinsic support has a lift vanishing on the
ambient support. The absolute-value test makes the conclusion pointwise. -/
theorem lift_zero_on_block_support (S : Submodule ℝ (Space (q+m+1)))
    (s : Module.finrank ℝ S = m+1) (c : Module.finrank ℝ Sᗮ = q)
    (B : Fin q → Body (q+m+1)) (pos : 0 < blockNormalization S c B) (A : Fin m → Body (m+1))
    (f : differenceSpace (m+1)) (zero : ∀ u ∈ (mixedAreaMeasure A : Measure (Sphere (m+1))).support, f.val u = 0) :
    ∀ u ∈ (mixedAreaMeasure (Fin.append B (includeBody S s ∘ A)) : Measure (Sphere (q+m+1))).support,
      (intrinsicLift S s f).val u = 0 := by
  let μ := (mixedAreaMeasure (Fin.append B (includeBody S s ∘ A)) : Measure (Sphere (q+m+1)))
  let g := (intrinsicLift S s f).val
  have e := (blockProjection_eq_iff S s c B pos _ _).mp (projection_lift_self S s c B pos (absoluteDifference f)) A
  have intr : shapeTests m (absoluteDifference f) A = 0 := by
    change (∫ u, |f.val u| ∂(mixedAreaMeasure A)) = 0
    exact integral_eq_zero_of_ae (Filter.mem_of_superset Measure.support_mem_ae (fun u hu => by simp [zero u hu]))
  rw [blockTrace_apply,intr,mul_eq_zero] at e
  have non : ((q+m).factorial : ℝ) / ((m.factorial : ℝ)*blockNormalization S c B) ≠ 0 :=
    (div_pos (by positivity) (mul_pos (by positivity) pos)).ne'
  have tot : (∫ u, |g u| ∂μ) = 0 := by
    have h := e.resolve_left non
    simpa only [intrinsicLift_abs] using h
  have hi : Integrable (fun u => |g u|) μ :=
    g.continuous.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ae := (integral_eq_zero_iff_of_nonneg (fun u => abs_nonneg (g u)) hi).mp tot
  exact Measure.support_subset_of_isClosed (μ:=μ) (isClosed_eq g.continuous continuous_const)
    (ae.mono fun _ h => abs_eq_zero.mp h)

/-- A linear intrinsic difference on its support lifts to the corresponding ambient
linear difference on the support of the full area measure. -/
theorem lift_linear_on_block_support (S : Submodule ℝ (Space (q+m+1)))
    (s : Module.finrank ℝ S = m+1) (c : Module.finrank ℝ Sᗮ = q)
    (B : Fin q → Body (q+m+1)) (pos : 0 < blockNormalization S c B) (A : Fin m → Body (m+1))
    (p w : differenceSpace (m+1)) (v : Space (m+1))
    (linear : ∀ u ∈ (mixedAreaMeasure A : Measure (Sphere (m+1))).support, p.val u-w.val u = ⟪u.val,v⟫) :
    ∀ u ∈ (mixedAreaMeasure (Fin.append B (includeBody S s ∘ A)) : Measure (Sphere (q+m+1))).support,
      (intrinsicLift S s p).val u - (intrinsicLift S s w).val u = ⟪u.val,includeCoordinates S s v⟫ := by
  let ℓ := asDifference (pointBody v) 0
  have inner (u : Sphere (m+1)) : ℓ.val u = ⟪u.val,v⟫ := by
    change h (pointBody v) u.val - h 0 u.val = _
    rw [h_point,h_zero,sub_zero]
  have ambient (u : Sphere (q+m+1)) : (intrinsicLift S s ℓ).val u = ⟪u.val,includeCoordinates S s v⟫ := by
    rw [show ℓ = asDifference (pointBody v) 0 from rfl,intrinsicLift_difference]
    change h (includeBody S s (pointBody v)) u.val - h (includeBody S s 0) u.val = _
    rw [h_includeBody,h_includeBody,h_point,h_zero,sub_zero]
    exact (real_inner_comm ..).trans ((inner_include S s v u.val).symm.trans (real_inner_comm ..))
  have z := lift_zero_on_block_support S s c B pos A (p-w-ℓ) (fun u hu => by
    change p.val u-w.val u-ℓ.val u = 0
    rw [linear u hu,inner,sub_self])
  intro u hu
  have h := z u hu
  rw [map_sub,map_sub] at h
  exact (sub_eq_zero.mp h).trans (ambient u)

/-- The projection of a support difference vanishing on the ambient area support is linear
on the intrinsic area support. This is the support transfer used to compare
representatives of the projected classes, valid for arbitrary compact convex bodies in all
slots. -/
theorem projection_linear_of_zero_on_support (S : Submodule ℝ (Space (q+(m+1)+1)))
    (s : Module.finrank ℝ S = m+2) (c : Module.finrank ℝ Sᗮ = q)
    (B : Fin q → Body (q+(m+1)+1)) (A : Fin (m+1) → Body (m+2))
    (span : spanningSpherical (mixedAreaMeasure A : Measure (Sphere (m+2))))
    {γ : ℝ} (hg : 0 < γ) (f : differenceSpace (q+(m+1)+1)) (p : differenceSpace (m+2))
    (rep : blockProjection S s c B hg f = (LinearMap.ker (shapeTests (m+1))).mkQ p)
    (zero : ∀ u ∈ (mixedAreaMeasure (Fin.append B (includeBody S s ∘ A)) : Measure (Sphere (q+(m+1)+1))).support,
      f.val u = 0) :
    ∃ x : Space (m+2), ∀ u ∈ (mixedAreaMeasure A : Measure (Sphere (m+2))).support, p.val u = ⟪u.val,x⟫ := by
  apply linear_on_support_of_dominated_diagonal (mixedAreaMeasure A : Measure (Sphere (m+2)))
    (mixedArea_centered A) span p.val
  intro Q _ bound
  let T : Fin (m+1) → Body (m+2) := fun _ => Q
  have inc := (ambient_block_domination S s c A T 2 B span bound).2
  apply blockProjection_balance S s c B hg f p rep T
  apply integral_eq_zero_of_ae
  exact Filter.mem_of_superset Measure.support_mem_ae (fun u hu => zero u (inc hu))

/-- Two ambient differences agreeing on the mixed area support have projected
representatives differing by a linear form on the intrinsic support. -/
theorem projected_components_agree (S : Submodule ℝ (Space (q+(m+1)+1)))
    (s : Module.finrank ℝ S = m+2) (c : Module.finrank ℝ Sᗮ = q)
    (B : Fin q → Body (q+(m+1)+1)) (A : Fin (m+1) → Body (m+2))
    (span : spanningSpherical (mixedAreaMeasure A : Measure (Sphere (m+2))))
    {γ : ℝ} (hg : 0 < γ) (f g : differenceSpace (q+(m+1)+1)) (p w : differenceSpace (m+2))
    (fp : blockProjection S s c B hg f = (LinearMap.ker (shapeTests (m+1))).mkQ p)
    (gw : blockProjection S s c B hg g = (LinearMap.ker (shapeTests (m+1))).mkQ w)
    (agree : ∀ u ∈ (mixedAreaMeasure (Fin.append B (includeBody S s ∘ A)) : Measure (Sphere (q+(m+1)+1))).support,
      f.val u = g.val u) :
    ∃ x : Space (m+2), ∀ u ∈ (mixedAreaMeasure A : Measure (Sphere (m+2))).support,
      p.val u-w.val u = ⟪u.val,x⟫ :=
  projection_linear_of_zero_on_support S s c B A span hg (f-g) (p-w)
    (by rw [map_sub,map_sub,fp,gw]) (fun u hu => sub_eq_zero.mpr (agree u hu))

/-- In any finite supported decomposition into a linear term and balanced block lifts,
the component belonging to a selected block agrees there with its normalized projection
up to a linear form. The other blocks may have different dimensions. -/
theorem component_of_supported_decomposition {ι : Type*} [Fintype ι]
    (S : Submodule ℝ (Space (q+(m+1)+1))) (s : Module.finrank ℝ S = m+2) (c : Module.finrank ℝ Sᗮ = q)
    (B : Fin q → Body (q+(m+1)+1)) (pos : 0 < blockNormalization S c B)
    (A : Fin (m+1) → Body (m+2)) (span : spanningSpherical (mixedAreaMeasure A : Measure (Sphere (m+2))))
    (b t : ι → ℕ) (F : ι → Submodule ℝ (Space (q+(m+1)+1))) (r : ∀ j, Module.finrank ℝ (F j) = b j+1)
    (T : ∀ j, Fin (b j) → Body (b j+1)) (Z : ∀ j, Fin (t j) → Body (q+(m+1)+1))
    (order : ∀ j, (List.ofFn B).Perm (List.ofFn (Z j) ++ List.ofFn (includeBody (F j) (r j) ∘ T j)))
    (ψ : ∀ j, differenceSpace (b j+1)) (bal : ∀ j, (∫ u, (ψ j).val u ∂(mixedAreaMeasure (T j))) = 0)
    (w ℓ : differenceSpace (q+(m+1)+1)) (x : Space (q+(m+1)+1))
    (linear : ∀ u : Sphere (q+(m+1)+1), ℓ.val u = ⟪u.val,x⟫) (φ p : differenceSpace (m+2))
    (rep : blockProjection S s c B pos w = (LinearMap.ker (shapeTests (m+1))).mkQ p)
    (agree : ∀ u ∈ (mixedAreaMeasure (Fin.append B (includeBody S s ∘ A)) : Measure (Sphere (q+(m+1)+1))).support,
      w.val u = (ℓ + intrinsicLift S s φ + ∑ j, intrinsicLift (F j) (r j) (ψ j)).val u) :
    ∃ v : Space (m+2), ∀ u ∈ (mixedAreaMeasure A : Measure (Sphere (m+2))).support,
      p.val u-φ.val u = ⟪u.val,v⟫ := by
  apply projected_components_agree S s c B A span pos w _ p φ rep _ agree
  have kill j := projection_lift_other S s c B pos (F j) (r j) (T j) (Z j) (order j) (ψ j) (bal j)
  rw [map_add,map_add,map_sum,blockProjection_kills_linear S s c B pos ℓ x linear,
    projection_lift_self S s c B pos φ]
  simp only [kill,Finset.sum_const_zero,zero_add,add_zero]

end AFEquality.SubspaceProduct
