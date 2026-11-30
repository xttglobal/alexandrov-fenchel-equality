/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChartMassNormalization

/-! Polarization and independent scaling of the first two entries in three dimensions. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory
open scoped NNReal ENNReal

/-- Explicit eight-term polarization of the mass in dimension three. -/
theorem mixedMongeAmpereMass_three (Ω D : Set (Space 3)) (f g h : Space 3 → ℝ) :
    6*mixedMongeAmpereMass Ω D ![f,g,h] =
    mongeAmpereMass Ω D (f+g+h)-mongeAmpereMass Ω D (f+g)-mongeAmpereMass Ω D (f+h)-
    mongeAmpereMass Ω D (g+h)+mongeAmpereMass Ω D f+mongeAmpereMass Ω D g+mongeAmpereMass Ω D h-
    mongeAmpereMass Ω D 0 := by
  classical
  have all : (Finset.univ : Finset (Finset (Fin 3))) =
    {∅,{0},{1},{2},{0,1},{0,2},{1,2},{0,1,2}} := by decide
  unfold mixedMongeAmpereMass
  rw [all]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty]
  norm_num [add_assoc,show ![f,g,h] (2:Fin 3)=h from rfl,
    show ({0,2}:Finset (Fin 3)).card=2 by decide,show ({1,2}:Finset (Fin 3)).card=2 by decide,
    show ({0,1,2}:Finset (Fin 3)).card=3 by decide]
  <;> ring

namespace Extrusion.MixedChartWindow
variable (W : MixedChartWindow 3) (i : Fin 4)

theorem mass_scale_two (f g h F G : W.Entry) (t : ℝ≥0)
    (one : ∀ x ∈ W.region, F.val x=t*f.val x) (two : ∀ x ∈ W.region, G.val x=t*g.val x) :
    W.mass i ![F,G,h] = (t:ℝ≥0∞) • ((t:ℝ≥0∞) • W.mass i ![f,g,h]) := by
  classical
  have zero (x : Space 3) : chartFunction i (pointBody 0) x=0 := by simp [chartFunction]
  have first := W.mass_update_smul_pointChart i ![f,g,h] 0 F t 0 (by simpa only [Matrix.cons_val_zero,zero,add_zero] using one)
  have second := W.mass_update_smul_pointChart i ![F,g,h] 1 G t 0 (by simpa only [Matrix.cons_val_one,Matrix.cons_val_zero,zero,add_zero] using two)
  have e : Function.update ![f,g,h] 0 F = ![F,g,h] := by funext a; fin_cases a <;> simp [Function.update]
  have d : Function.update ![F,g,h] 1 G = ![F,G,h] := by funext a; fin_cases a <;> simp [Function.update]
  rwa [d,← e,first] at second

/-- Scaling the first two slots in the explicit polarization. All quantities
are evaluated on the open region D. -/
theorem scaled_three_mass (f g h F G : W.Entry) (t : ℝ≥0)
    (one : ∀ x ∈ W.region, F.val x=t*f.val x) (two : ∀ x ∈ W.region, G.val x=t*g.val x)
    {D : Set (Space 3)} (op : IsOpen D) (inc : D⊆interior W.region) :
    6*(t:ℝ)^2*(W.mass i ![f,g,h]).real D =
      mongeAmpereMass W.domain D (F.val+G.val+h.val)-mongeAmpereMass W.domain D (F.val+G.val)-
      mongeAmpereMass W.domain D (F.val+h.val)-mongeAmpereMass W.domain D (G.val+h.val)+
      mongeAmpereMass W.domain D F.val+mongeAmpereMass W.domain D G.val+mongeAmpereMass W.domain D h.val-
      mongeAmpereMass W.domain D 0 := by
  have e := W.mass_open i ![F,G,h] op
  rw [inter_eq_left.mpr inc,W.mass_scale_two i f g h F G t one two,measureReal_ennreal_smul_apply,
    measureReal_ennreal_smul_apply] at e
  have slots : (fun j : Fin 3 => (![F,G,h] j).val)=![F.val,G.val,h.val] := by funext j; fin_cases j <;> rfl
  rw [slots] at e
  have id := mixedMongeAmpereMass_three W.domain D F.val G.val h.val
  rw [← e] at id
  simp only [ENNReal.coe_toReal] at id
  linarith only [id,show 6*(t:ℝ)^2*(W.mass i ![f,g,h]).real D=6*((t:ℝ)*(t*(W.mass i ![f,g,h]).real D)) by ring]

end Extrusion.MixedChartWindow
end AFEquality
