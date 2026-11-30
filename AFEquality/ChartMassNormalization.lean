/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallLeafMass
import AFEquality.ChartMassAlgebra
import AFEquality.PointSlot

/-! Affine normalization and positive scaling of individual slots of the
mixed chart measure, allowing an arbitrary order of the entries. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set MeasureTheory Function
open scoped NNReal ENNReal
variable {m : ℕ} (W : MixedChartWindow (m+1)) (i : Fin (m+2))

theorem mass_reindex (F : Fin (m+1) → W.Entry) (σ : Equiv.Perm (Fin (m+1))) :
    W.mass i (F ∘ σ) = W.mass i F := by
  unfold mass
  rw [show W.representative i ∘ (F ∘ σ) = (W.representative i ∘ F) ∘ σ from rfl,bodyChartMeasure_perm]

theorem mass_zero_of_pointChart (F : Fin (m+1) → W.Entry) (j : Fin (m+1)) (q : Space (m+2))
    (eq : EqOn (chartFunction i (pointBody q)) (F j).val W.region) :
    W.mass i F = 0 := by
  classical
  let D := update (W.representative i ∘ F) j (pointBody q)
  have atj : D j = pointBody q := update_self ..
  have all (a) : EqOn (chartFunction i (D a)) (F a).val W.region := by
    rcases eq_or_ne a j with rfl|ne
    · rwa [atj]
    · simpa only [D,update_of_ne ne,Function.comp_apply] using W.representative_eq i (F a)
  rw [W.mass_eq_restrict_of_representation i F D all]
  have zero := (mixedAreaMeasure_represents D).unique (mixedAreaMeasure_zero_of_point j q atj)
  unfold bodyChartMeasure chartWeightedMeasure
  simp only [zero,withDensity_zero_left]
  change (Measure.comap _ (0 : Measure (Sphere (m+2)))).restrict _ = 0
  simp

/-- A change of scale and supporting affine plane in any one entry. -/
theorem mass_update_smul_pointChart (F : Fin (m+1) → W.Entry) (j : Fin (m+1)) (f : W.Entry)
    (t : ℝ≥0) (q : Space (m+2))
    (eq : ∀ x ∈ W.region, f.val x = t*(F j).val x+chartFunction i (pointBody q) x) :
    W.mass i (update F j f) = (t:ℝ≥0∞) • W.mass i F := by
  classical
  let σ := Equiv.swap 0 j
  let B := Fin.tail (F ∘ σ)
  let a : W.Entry := ⟨chartFunction i (pointBody q),(convexOn_chartFunction i _).subset (subset_univ _) W.convex⟩
  have row (g : W.Entry) : (update F j g) ∘ σ = Fin.cons g B := by
    funext l
    refine Fin.cases ?_ (fun k => ?_) l
    · simp [σ]
    · change update F j g (σ k.succ)=F (σ k.succ)
      exact update_of_ne (fun e => Fin.succ_ne_zero k (σ.injective (e.trans (Equiv.swap_apply_left 0 j).symm))) _ _
  have old : F ∘ σ = Fin.cons (F j) B := by simpa only [update_eq_self] using row (F j)
  have zero := W.mass_zero_of_pointChart i (Fin.cons a B) 0 q (fun _ _ => rfl)
  rw [← W.mass_reindex i (update F j f) σ,row,← W.mass_reindex i F σ,old,
    W.mass_smul_add i t (F j) a f B eq,zero,add_zero]

end AFEquality.Extrusion.MixedChartWindow
