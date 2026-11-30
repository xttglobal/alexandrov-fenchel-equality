/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.OneAxisMass
import AFEquality.ChartMassThree

/-! Two convex slots depending on the same coordinate have zero mixed
mass against an arbitrary third slot, including singular potentials. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set Filter MeasureTheory
open scoped NNReal ENNReal

variable (W : MixedChartWindow 3) (i : Fin 4)

private theorem zero_of_subquadratic {m C H : ℝ} (c : 0≤C) (h : 0≤H)
    (bounds : ∀ t : ℝ, 0≤t → 6*t^2*m ≤ C*(t+1)+H) : m≤0 := by
  by_contra! pos
  let t := (2*C+H+1)/(6*m)+1
  have big : 1≤t := by dsimp [t]; linarith [div_nonneg (by linarith : 0≤2*C+H+1) (by positivity : 0≤6*m)]
  have eq : 6*m*t=2*C+H+1+6*m := by dsimp [t]; field_simp <;> ring
  have lower := mul_le_mul_of_nonneg_right (show 2*C+H+1≤6*m*t by linarith) (zero_le_one.trans big)
  have upper := bounds t (zero_le_one.trans big)
  nlinarith only [lower,upper,big,mul_le_mul_of_nonneg_left big c,mul_le_mul_of_nonneg_left big h]

/-- Vanishing of the axial diagonal of the mixed Hessian in the cylindrical
limit. The conclusion is equality of measures on the entire chart window. -/
theorem mass_zero_of_parallel_slots (a : Fin 3) (f g h : W.Entry)
    (faxis : ∀ x ∈ W.domain, ∀ y ∈ W.domain, x a=y a → f.val x=f.val y)
    (gaxis : ∀ x ∈ W.domain, ∀ y ∈ W.domain, x a=y a → g.val x=g.val y) :
    W.mass i ![f,g,h]=0 := by
  let D := interior W.region
  let A : W.Entry := ⟨f.val+g.val,f.property.add g.property⟩
  have aa (x) (hx : x∈W.domain) (y) (hy : y∈W.domain) (eq : x a=y a) : A.val x=A.val y :=
    congrArg₂ (·+·) (faxis x hx y hy eq) (gaxis x hx y hy eq)
  obtain ⟨C,hC,bound⟩ := W.mongeAmpereMass_one_axis_growth a A h (D:=D) interior_subset aa
  let M := (W.mass i ![f,g,h]).real D
  let H := mongeAmpereMass W.domain D h.val
  have zero : M≤0 := by
    apply zero_of_subquadratic hC (show 0≤H from ENNReal.toReal_nonneg)
    intro t ht
    let scale (q : W.Entry) : W.Entry := ⟨fun x => t*q.val x,q.property.smul ht⟩
    let F := scale f
    let G := scale g
    have eq := W.scaled_three_mass i f g h F G ⟨t,ht⟩ (fun _ _ => rfl) (fun _ _ => rfl)
      (D:=D) isOpen_interior Subset.rfl
    obtain ⟨b,hb⟩ := exists_ne a
    have single (q : W.Entry) (axis : ∀ x ∈ W.domain, ∀ y ∈ W.domain, x a=y a → q.val x=q.val y) :
        mongeAmpereMass W.domain D (scale q).val=0 := by
      apply mongeAmpereMass_zero_of_constant_axis W.isOpen (interior_subset.trans W.subset) b
      intro x hx u hu
      apply congrArg (t*·)
      apply axis _ hu _ (W.subset (interior_subset hx))
      simp [PiLp.add_apply,PiLp.smul_apply,hb,Ne.symm hb]
    rw [single f faxis,single g gaxis] at eq
    have sum : F.val+G.val+h.val = fun x => t*A.val x+h.val x := by
      funext x
      change t*f.val x+t*g.val x+h.val x=t*(f.val x+g.val x)+h.val x
      ring
    rw [sum] at eq
    have nn (v : Space 3 → ℝ) : 0≤mongeAmpereMass W.domain D v := ENNReal.toReal_nonneg
    change 6*t^2*M ≤ C*(t+1)+H
    change 6*t^2*M = _ at eq
    linarith only [eq,bound t ht,nn (F.val+G.val),nn (F.val+h.val),nn (G.val+h.val),nn 0]
  have ev : W.mass i ![f,g,h] D=0 :=
    (((ENNReal.toReal_eq_zero_iff _)).mp (zero.antisymm ENNReal.toReal_nonneg)).resolve_right (measure_ne_top _ _)
  have whole : W.mass i ![f,g,h] univ = W.mass i ![f,g,h] D := by
    unfold mass
    rw [Measure.restrict_apply_univ,Measure.restrict_apply isOpen_interior.measurableSet,inter_self]
  exact Measure.measure_univ_eq_zero.mp (whole.trans ev)

end AFEquality.Extrusion.MixedChartWindow
