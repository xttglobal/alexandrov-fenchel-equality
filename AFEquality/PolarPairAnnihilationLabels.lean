/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolarPairAnnihilationDensity
import Mathlib.MeasureTheory.Integral.Prod

/-! Restrict the labels of a Hessian pencil to a conull set.
The chord heights are preserved by this reparametrization. -/

noncomputable section
namespace AFEquality.Extrusion.PolarPair
open Set MeasureTheory WallEdge
variable {Y : Type*} [MeasurableSpace Y] {U : Set Y} {β : Measure Y}

theorem subtype_labels_preserving (meas : MeasurableSet U) (carried : ∀ᵐ y ∂β, y ∈ U) :
    MeasurePreserving (Subtype.val : U → Y) (β.comap Subtype.val) β := by
  refine ⟨measurable_subtype_coe,?_⟩
  rw [map_comap_subtype_coe meas,Measure.restrict_eq_self_of_ae_mem carried]

theorem RepresentsHessian.subtype_labels [IsFiniteMeasure β] (I : Set ℝ) (meas : MeasurableSet U)
    (carried : ∀ᵐ y ∂β, y ∈ U) (H : Tensor 3) (O : Set (Space 3))
    (X : Y × ℝ → Space 3) (M : Y × ℝ → Mat 3)
    (rep : RepresentsHessian H O (β.prod (volume.restrict I)) X M) :
    RepresentsHessian H O ((β.comap (Subtype.val : U → Y)).prod (volume.restrict I))
      (fun z => X (z.1.val,z.2)) (fun z => M (z.1.val,z.2)) := by
  let e := Prod.map (Subtype.val : U → Y) (id : ℝ → ℝ)
  have mp : MeasurePreserving e ((β.comap (Subtype.val : U → Y)).prod (volume.restrict I))
      (β.prod (volume.restrict I)) := (subtype_labels_preserving meas carried).prod (MeasurePreserving.id _)
  have emb : MeasurableEmbedding e := (MeasurableEmbedding.subtype_coe meas).prodMap MeasurableEmbedding.id
  constructor
  intro ζ ct cs sub a b
  let h := fun z : Y × ℝ => ζ (X z) * M z a b
  obtain ⟨int,eq⟩ := rep.test ζ ct cs sub a b
  exact ⟨mp.integrable_comp_of_integrable int,eq.trans (mp.integral_comp emb h).symm⟩

theorem subtype_labels_nonzero [IsFiniteMeasure β] (meas : MeasurableSet U)
    (carried : ∀ᵐ y ∂β, y ∈ U) (nonzero : β ≠ 0) : β.comap (Subtype.val : U → Y) ≠ 0 := by
  intro h
  have eq := (subtype_labels_preserving meas carried).map_eq
  rw [h,Measure.map_zero] at eq
  exact nonzero eq.symm

end AFEquality.Extrusion.PolarPair
