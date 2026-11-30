/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SheetNormalizedPotential
import AFEquality.SheetVesselPullback
import AFEquality.ChartMassNormalization

/-! The mixed-nullity hypothesis after pulling back the functions
and subtracting the affine supporting plane from the double entry. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Extrusion MeasureTheory RuledQuadric
open scoped NNReal ENNReal RealInnerProductSpace

private theorem point_chart_of_affine {n : ℕ} (i : Fin (n+1)) (p : Space n →L[ℝ] ℝ) (b : ℝ) :
    ∃ q : Space (n+1), ∀ x : Space n, chartFunction i (pointBody q) x = p x+b := by
  let L := InnerProductSpace.toDual ℝ (Space n)
  let q := insertZero i (L.symm p) - b • EuclideanSpace.single i 1
  have drop : dropCoordinate i q=L.symm p := by
    ext j
    simp [q,dropCoordinate,insertZero,Fin.succAbove_ne,PiLp.sub_apply,PiLp.smul_apply]
  have last : q i= -b := by simp [q,insertZero,PiLp.sub_apply,PiLp.smul_apply]
  refine ⟨q,fun x => ?_⟩
  rw [chartFunction,h_point,inner_chartVector,drop,last,real_inner_comm,InnerProductSpace.toDual_symm_apply]
  ring

/-- The nullity for the original triple passes to the exact normalized
triple used by the compact-slope flux test. -/
theorem sheet_normalized_null (W : MixedChartWindow 3) (i : Fin 4) {Ω A D : Set (Space 3)}
    (op : IsOpen Ω) (oa : IsOpen A) (ca : IsCompact (closure A)) (ao : closure A⊆Ω)
    (ne : A.Nonempty) (od : IsOpen D) (di : D⊆interior W.region)
    (F : Fin 3 → Space 3 → ℝ) (cv : ∀ j, ConvexOn ℝ Ω (F j)) (zero : mixedMongeAmpereMass Ω A F=0)
    (c δ : ℝ) (hd : δ≠0) (p : RuledSlope) {m : ℝ} (mp : 0<m)
    (into : MapsTo (sheetDilation c δ) W.domain Ω) (inD : MapsTo (sheetDilation c δ) D A) :
    let old (j : Fin 3) : W.Entry := ⟨(F j) ∘ sheetDilation c δ,convexOn_sheetDilation W.convex (cv j) c δ hd into⟩
    let G : W.Entry := ⟨sheetNormalized (F 2) c δ p m,sheetNormalized_convex W.convex (cv 2) c δ hd p mp into⟩
    W.mass i ![old 1,old 0,G] D=0 := by
  intro old G
  let M := sheetTransformation c δ hd
  have dv := di.trans (interior_subset.trans W.subset)
  have null := perspective_null M op W.isOpen oa od W.convex ca ao ne dv
    (fun x _ => (show 0<weight M x from zero_lt_one))
    (fun x hx => by simpa only [M,chart_sheetTransformation] using into hx)
    (fun x hx => by simpa only [M,chart_sheetTransformation] using inD hx) F cv zero
  have slotEq : (fun j => perspective M (F j)) = fun j => (old j).val := by
    funext j x
    exact perspective_sheetTransformation c δ hd (F j) x
  rw [slotEq] at null
  have actual : W.mass i old D=0 := by
    have real := W.mass_open i old od
    rw [inter_eq_left.mpr di] at real
    exact ((ENNReal.toReal_eq_zero_iff _).mp (real.trans null)).resolve_right (measure_ne_top _ _)
  let s : ℝ≥0 := ⟨m⁻¹,inv_nonneg.mpr mp.le⟩
  let Q := (-m⁻¹) • p.comp (sheetLinear c δ hd).toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨q,hq⟩ := point_chart_of_affine i Q (-m⁻¹*F 2 (gridPoint 0 c))
  have e₀ : sheetDilation c δ 0=gridPoint 0 c := by ext j; fin_cases j <;> simp [sheetDilation,gridPoint]
  have aff (x) : G.val x=s*(old 2).val x+chartFunction i (pointBody q) x := by
    have delta := sheetDilation_sub c δ hd x 0
    rw [e₀,sub_zero] at delta
    rw [hq]
    change (F 2 (sheetDilation c δ x)-(F 2 (gridPoint 0 c)+p (sheetDilation c δ x-gridPoint 0 c)))/m =
      m⁻¹*F 2 (sheetDilation c δ x)+((-m⁻¹)*p (sheetLinear c δ hd x)+ -m⁻¹*F 2 (gridPoint 0 c))
    rw [delta,div_eq_inv_mul]; ring
  have measure := W.mass_update_smul_pointChart i old 2 G s q (fun x _ => aff x)
  have reorder : (![old 1,old 0,G] : Fin 3 → W.Entry) = Function.update old 2 G ∘ Equiv.swap 0 1 := by
    funext j
    fin_cases j <;> simp [Function.update,Equiv.swap_apply_of_ne_of_ne]
  rw [reorder,W.mass_reindex,measure,Measure.smul_apply,actual,smul_zero]

end AFEquality.Parabolic
