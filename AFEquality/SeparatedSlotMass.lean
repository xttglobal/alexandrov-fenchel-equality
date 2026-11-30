/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SeparatedSlopeLower
import AFEquality.ChartMassThree

/-! Positivity of the mixed measure in a box from independent
one-dimensional bends and a transverse bend of its third entry. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set MeasureTheory
open scoped NNReal ENNReal

variable (W : MixedChartWindow 3) (i : Fin 4)

/-- Independent bending of two coordinate potentials and a common family
of interior tilts of the third potential force strictly positive mixed
mass. This uses the full Alexandrov measure, including singular parts. -/
theorem mass_pos_of_rectangular_bends (U V : ℝ → ℝ) (G : W.Entry)
    (cu : ConvexOn ℝ W.domain (fun x => U (x 0))) (cv : ConvexOn ℝ W.domain (fun x => V (x 2)))
    {D : Set (Space 3)} (op : IsOpen D) (inD : D⊆interior W.region)
    {z r : Fin 3 → ℝ} (rp : ∀ j, 0<r j) (box : centeredBox z r ⊆ D)
    (bu : 2*U (z 0)<U (z 0-r 0)+U (z 0+r 0)) (bv : 2*V (z 2)<V (z 2-r 2)+V (z 2+r 2))
    {l h : ℝ} (lh : l<h)
    (bg : ∀ p∈Icc l h, ∀ x∈centeredBox z r, x 1=z 1-r 1 ∨ x 1=z 1+r 1 →
      G.val (boxReset z 1 x)+(x 1-z 1)*p<G.val x) :
    0 < (W.mass i ![⟨_,cu⟩,⟨_,cv⟩,G]).real D := by
  let f : W.Entry := ⟨_,cu⟩
  let g : W.Entry := ⟨_,cv⟩
  have dreg := inD.trans interior_subset
  have dd := dreg.trans W.subset
  have clreg : closure D ⊆ W.region := closure_minimal dreg W.compact.isClosed
  obtain ⟨N,c,cp,lower⟩ := separated_slope_quadratic_growth W.isOpen rp (box.trans dd) (interior_subset.trans box)
    (W.compact.of_isClosed_subset isClosed_closure clreg) (clreg.trans W.subset) U V G.val cu cv G.property bu bv lh bg
  obtain ⟨A,ha,one⟩ := W.mongeAmpereMass_one_axis_growth 0 f G dreg (fun _ _ _ _ e => congrArg U e)
  obtain ⟨B,hb,two⟩ := W.mongeAmpereMass_one_axis_growth 2 g G dreg (fun _ _ _ _ e => congrArg V e)
  let t := max 1 (max N (2*(A+B)/c+1))
  have t1 : 1≤t := le_max_left _ _
  have tn : N≤t := (le_max_left ..).trans (le_max_right ..)
  have tl : 2*(A+B)/c < t := (lt_add_one _).trans_le ((le_max_right ..).trans (le_max_right ..))
  have tp : 0<t := zero_lt_one.trans_le t1
  let F : W.Entry := ⟨fun x => t*U (x 0),cu.smul tp.le⟩
  let H : W.Entry := ⟨fun x => t*V (x 2),cv.smul tp.le⟩
  have eq := W.scaled_three_mass i f g G F H ⟨t,tp.le⟩ (fun _ _ => rfl) (fun _ _ => rfl) op inD
  have miss : mongeAmpereMass W.domain D (F.val+H.val)=0 := by
    apply mongeAmpereMass_zero_of_constant_axis W.isOpen dd 1
    intro x hx u hy
    change t*U ((x+u • EuclideanSpace.single (1:Fin 3) 1 : Space 3) 0)+t*V ((x+u • EuclideanSpace.single (1:Fin 3) 1 : Space 3) 2)=_
    simp [F,H,PiLp.add_apply,PiLp.smul_apply]
  have zero : mongeAmpereMass W.domain D 0=0 :=
    mongeAmpereMass_zero_of_constant_axis W.isOpen dd 1 _ (fun _ _ _ _ => rfl)
  rw [miss,zero,sub_zero,sub_zero] at eq
  by_contra! fail
  have m : (W.mass i ![f,g,G]).real D=0 := le_antisymm fail ENNReal.toReal_nonneg
  rw [m,mul_zero] at eq
  have o : mongeAmpereMass W.domain D (F.val+G.val) ≤ A*(t+1) := one t tp.le
  have p : mongeAmpereMass W.domain D (H.val+G.val) ≤ B*(t+1) := two t tp.le
  have big : c*t^2 ≤ mongeAmpereMass W.domain D (F.val+H.val+G.val) := lower t tn
  have nn (v : Space 3 → ℝ) : 0≤mongeAmpereMass W.domain D v := ENNReal.toReal_nonneg
  have compare : c*t^2 ≤ (A+B)*(t+1) := by nlinarith only [eq,o,p,big,nn F.val,nn H.val,nn G.val]
  nlinarith only [compare,mul_lt_mul_of_pos_right ((div_lt_iff₀ cp).mp tl) tp,
    mul_le_mul_of_nonneg_left t1 (add_nonneg ha hb)]

end AFEquality.Extrusion.MixedChartWindow
