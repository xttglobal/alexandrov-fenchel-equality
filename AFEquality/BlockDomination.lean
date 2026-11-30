/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BlockMeasureRelations
import AFEquality.MinkowskiExistence
import Mathlib.MeasureTheory.Measure.Sub

/-! Domination of ambient mixed area measures from intrinsic domination. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped RealInnerProductSpace NNReal
variable {q d : ℕ}

theorem mixedArea_centered (D : Fin d → Body (d+1)) :
    centeredSpherical (mixedAreaMeasure D : Measure (Sphere (d+1))) := by
  intro x
  have eq := (mixedAreaMeasure_represents D).2 (pointBody x)
  rw [mixedVolume_point (Ks:=Fin.cons (pointBody x) D) 0 x (Fin.cons_zero ..),mul_zero] at eq
  simpa only [sphereSupport,ContinuousMap.coe_mk,h_point] using eq

private theorem realize_difference (A A' : Fin (d+1) → Body (d+2)) (c : ℝ≥0)
    (sp : spanningSpherical (mixedAreaMeasure A : Measure (Sphere (d+2))))
    (le : (mixedAreaMeasure A' : Measure (Sphere (d+2))) ≤ c • (mixedAreaMeasure A : Measure (Sphere (d+2)))) :
    ∃ Q : Body (d+2), (mixedAreaMeasure A' : Measure (Sphere (d+2))) +
      (mixedAreaMeasure (fun _ : Fin (d+1) => Q) : Measure (Sphere (d+2))) =
        (c+1) • (mixedAreaMeasure A : Measure (Sphere (d+2))) := by
  let μ : Measure (Sphere (d+2)) := mixedAreaMeasure A
  let μ' : Measure (Sphere (d+2)) := mixedAreaMeasure A'
  let ν := (c • μ - μ') + μ
  have cover : μ' + ν = (c+1) • μ := by
    dsimp [ν]
    rw [← add_assoc,add_comm μ' _,Measure.sub_add_cancel_of_le le,add_smul,one_smul]
  have span : spanningSpherical ν := by
    apply top_unique
    rw [← sp]
    exact Submodule.span_mono (image_mono (Measure.support_mono (Measure.le_add_left (le_refl μ))))
  have center : centeredSpherical ν := by
    intro x
    let g := fun u : Sphere (d+2) => ⟪u.val,x⟫
    have gi (ρ : Measure (Sphere (d+2))) [IsFiniteMeasure ρ] : Integrable g ρ :=
      (continuous_subtype_val.inner continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have eq := congrArg (fun ρ : Measure (Sphere (d+2)) => ∫ u, g u ∂ρ) cover
    rw [integral_add_measure (gi _) (gi _),integral_smul_nnreal_measure] at eq
    have ca : (∫ u, g u ∂μ) = 0 := mixedArea_centered A x
    have cb : (∫ u, g u ∂μ') = 0 := mixedArea_centered A' x
    rwa [ca,cb,zero_add,smul_zero] at eq
  obtain ⟨Q,_,area⟩ := minkowski_existence ν center span
  exact ⟨Q,area ▸ cover⟩

/-- Any additional ambient tuple preserves domination up to a positive factor,
and the support of the smaller ambient measure is contained in the larger support. -/
theorem ambient_block_domination (S : Submodule ℝ (Space (q+d+1)))
    (s : Module.finrank ℝ S = d+1) (h : Module.finrank ℝ Sᗮ = q)
    (A A' : Fin d → Body (d+1)) (c : ℝ≥0) (B : Fin q → Body (q+d+1))
    (sp : spanningSpherical (mixedAreaMeasure A : Measure (Sphere (d+1))))
    (bound : (mixedAreaMeasure A' : Measure (Sphere (d+1))) ≤ c • (mixedAreaMeasure A : Measure (Sphere (d+1)))) :
    let M := fun E : Fin d → Body (d+1) =>
      (mixedAreaMeasure (Fin.append B (includeBody S s ∘ E)) : Measure (Sphere (q+d+1)))
    M A' ≤ (c+1) • M A ∧ (M A').support ⊆ (M A).support := by
  dsimp only
  let M := fun E : Fin d → Body (d+1) =>
    (mixedAreaMeasure (Fin.append B (includeBody S s ∘ E)) : Measure (Sphere (q+d+1)))
  change M A' ≤ (c+1) • M A ∧ (M A').support ⊆ (M A).support
  suffices le : M A' ≤ (c+1) • M A from ⟨le,(Measure.absolutelyContinuous_of_le_smul
    (c := ((c+1 : ℝ≥0) : ENNReal)) le).support_mono⟩
  cases d with
  | zero =>
    have equal : A' = A := Subsingleton.elim _ _
    rw [equal,add_smul,one_smul]
    exact Measure.le_add_left le_rfl
  | succ k =>
    obtain ⟨Q,rel⟩ := realize_difference A A' c sp bound
    let E : Fin 3 → Fin (k+1) → Body (k+2) := ![A',fun _ => Q,A]
    let a : Fin 3 → ℝ≥0 := ![1,1,0]
    let b : Fin 3 → ℝ≥0 := ![0,0,c+1]
    have eq := ambient_block_measure_relation S s h E a b B
    have intrinsic : (∑ j, a j • (mixedAreaMeasure (E j) : Measure (Sphere (k+2)))) =
        ∑ j, b j • (mixedAreaMeasure (E j) : Measure (Sphere (k+2))) := by
      simpa [E,a,b,Fin.sum_univ_succ] using rel
    have ambient : M A' + M (fun _ => Q) = (c+1) • M A := by
      simpa [E,a,b,Fin.sum_univ_succ,M] using eq intrinsic
    exact (Measure.le_add_right (le_refl (M A'))).trans_eq ambient

end AFEquality.SubspaceProduct
