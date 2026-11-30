/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FlatLineSupport
import Mathlib.Analysis.Convex.Mul

/-! Identification of the local comparison support.
For the other references fixed, the quadratic test q(x) = ‖x‖² and the
Euclidean ball reference have exactly the same open null sets in a chart. -/

noncomputable section
namespace AFEquality.Extrusion
open Set Metric MeasureTheory

theorem convex_quadratic_minus_ball_chart {n : ℕ} (i : Fin (n+1)) :
    ConvexOn ℝ univ (fun x : Space n => ‖x‖^2-chartFunction i (ballBody _) x) := by
  let b := chartFunction i (ballBody (n+1))
  have val (x : Space n) : b x=Real.sqrt (1+‖x‖^2) := (h_ball _).trans (norm_chartVector i x)
  have sq (x : Space n) : (b x)^2=1+‖x‖^2 := by rw [val,Real.sq_sqrt (by positivity)]
  have minB (x : Space n) : 1 ≤ b x := by rw [val]; exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg ‖x‖])
  have c : ConvexOn ℝ univ (fun x => b x-1) :=
    (convexOn_chartFunction i (ballBody _)).sub (concaveOn_const (1:ℝ) convex_univ)
  have d := c.pow (fun x _ => sub_nonneg.mpr (minB x)) 2
  have q := (convexOn_norm (s := (univ : Set (Space n))) convex_univ).pow (fun x _ => norm_nonneg x) 2
  apply (((d.add q).smul (by norm_num : 0 ≤ (1/2 : ℝ))).add_const (-1)).congr
  intro x _
  change (1/2 : ℝ)*((b x-1)^2+‖x‖^2)+ -1=‖x‖^2-b x
  nlinarith only [sq x]

theorem quadratic_chart_null_iff {m : ℕ} (i : Fin (m+2)) (C : Fin m → Body (m+2))
    {D : Set (Space (m+1))} (op : IsOpen D) (compact : IsCompact (closure D)) (ne : D.Nonempty) :
    mixedMongeAmpereMass univ D (Fin.cons (fun x : Space (m+1) => ‖x‖^2) (fun j => chartFunction i (C j)))=0 ↔
      (mixedAreaMeasure (Fin.cons (ballBody _) C)).toMeasure (gnomonic i '' D)=0 := by
  let B := ballBody (m+2)
  let q (x : Space (m+1)) := ‖x‖^2
  obtain ⟨P,_,on⟩ := exists_body_chart_eqOn i isOpen_univ compact (subset_univ _) (convex_quadratic_minus_ball_chart i) ne.closure
  let T : Fin (m+1) → Body (m+2) := Fin.cons (B+P) C
  let F : Fin (m+1) → Space (m+1) → ℝ := Fin.cons q (fun j => chartFunction i (C j))
  have qconv : ConvexOn ℝ univ q := (convexOn_norm convex_univ).pow (fun _ _ => norm_nonneg _) 2
  have eq (j : Fin (m+1)) : EqOn (chartFunction i (T j)) (F j) D := by
    refine Fin.cases ?_ (fun _ _ _ => rfl) j
    intro x hx
    change h (B+P) (chartVector i x)=q x
    rw [h_add]
    change chartFunction i B x+chartFunction i P x=q x
    rw [on (subset_closure hx)]
    dsimp [q,B]; ring
  have h := mixedMass_eq_of_agree_near isOpen_univ isOpen_univ op (subset_univ _) (subset_univ _)
    (Subset.rfl : D ⊆ D) (fun j => chartFunction i (T j)) F (fun j => convexOn_chartFunction i _)
    (fun j => Fin.cases qconv (fun _ => convexOn_chartFunction i _) j) convex_univ convex_univ eq
  change mixedMongeAmpereMass univ D F=0 ↔ _
  rw [← h,mixed_chart_null_iff i T op]
  change (mixedAreaMeasure (Fin.cons (B+P) C)).toMeasure _ =0 ↔ _
  rw [area_cons_add,Measure.add_apply,add_eq_zero]
  refine ⟨And.left,fun hz => ⟨hz,?_⟩⟩
  let μ (A : Body (m+2)) := (mixedAreaMeasure (Fin.cons A C)).toMeasure
  apply measure_mono_null _ (Measure.measure_compl_support (μ := μ P))
  intro w hw hp
  have hb := area_support_subset_ball μ (fun _ => mixedAreaMeasure_represents _) P hp
  exact ((Measure.mem_support_iff_forall _).mp hb _ (((isOpenMap_gnomonic i) D op).mem_nhds hw)).ne' hz

end AFEquality.Extrusion
