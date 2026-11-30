/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChartMassAlgebra
import Mathlib.MeasureTheory.VectorMeasure.Basic

/-! The first mixed Monge–Ampère entry as a real-linear, signed measure on differences of convex functions. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set MeasureTheory
open scoped NNReal ENNReal
variable {m : ℕ} (W : MixedChartWindow (m+1))

def zeroEntry : W.Entry := ⟨0,convexOn_const _ W.convex⟩
def addEntry (f g : W.Entry) : W.Entry := ⟨f.val+g.val,f.property.add g.property⟩
def scaleEntry (c : ℝ≥0) (f : W.Entry) : W.Entry := ⟨(c:ℝ) • f.val,ConvexOn.smul c.coe_nonneg f.property⟩

/-- Differences of functions convex on the fixed open chart. -/
def dcSpace : Submodule ℝ (Space (m+1) → ℝ) where
  carrier := {h | ∃ f g : W.Entry, h = f.val-g.val}
  zero_mem' := ⟨W.zeroEntry,W.zeroEntry,(sub_self _).symm⟩
  add_mem' := by
    rintro _ _ ⟨f,g,rfl⟩ ⟨p,q,rfl⟩
    exact ⟨W.addEntry f p,W.addEntry g q,by change _ = (f.val+p.val)-(g.val+q.val); abel⟩
  smul_mem' := by
    rintro c _ ⟨f,g,rfl⟩
    by_cases hc : 0 ≤ c
    · exact ⟨W.scaleEntry ⟨c,hc⟩ f,W.scaleEntry ⟨c,hc⟩ g,smul_sub ..⟩
    · let t : ℝ≥0 := ⟨-c,by linarith⟩
      exact ⟨W.scaleEntry t g,W.scaleEntry t f,by change _ = (-c) • g.val-(-c) • f.val; rw [smul_sub,neg_smul,neg_smul]; abel⟩

def ofEntry (f : W.Entry) : W.dcSpace := ⟨f.val,f,W.zeroEntry,by change f.val=f.val-0; simp⟩

variable (i : Fin (m+2)) (B : Fin m → W.Entry)

def positiveOperator (f : W.Entry) : SignedMeasure (Space (m+1)) := (W.mass i (Fin.cons f B)).toSignedMeasure

private theorem operator_axpy (t : ℝ≥0) (f g h : W.Entry) (eq : ∀ x ∈ W.region, h.val x=t*f.val x+g.val x) :
    W.positiveOperator i B h = (t:ℝ) • W.positiveOperator i B f + W.positiveOperator i B g := by
  have e : W.mass i (Fin.cons h B) = t • W.mass i (Fin.cons f B)+W.mass i (Fin.cons g B) := W.mass_smul_add i t f g h B eq
  have signed_congr {μ ν : Measure (Space (m+1))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (h : μ=ν) : μ.toSignedMeasure=ν.toSignedMeasure := by subst ν; rfl
  unfold positiveOperator
  rw [signed_congr e,Measure.toSignedMeasure_add,Measure.toSignedMeasure_smul]
  rfl

private theorem operator_add (f g : W.Entry) :
    W.positiveOperator i B (W.addEntry f g) = W.positiveOperator i B f + W.positiveOperator i B g := by
  simpa only [NNReal.coe_one,one_smul] using W.operator_axpy i B 1 f g (W.addEntry f g) (fun x _ => by simp [addEntry])

private theorem operator_zero : W.positiveOperator i B W.zeroEntry = 0 := by
  have e := W.operator_add i B W.zeroEntry W.zeroEntry
  have z : W.addEntry W.zeroEntry W.zeroEntry = W.zeroEntry := Subtype.ext (zero_add _)
  rw [z] at e
  exact (add_eq_left.mp e.symm)

private theorem operator_scale (t : ℝ≥0) (f : W.Entry) :
    W.positiveOperator i B (W.scaleEntry t f) = (t:ℝ) • W.positiveOperator i B f := by
  simpa only [W.operator_zero,add_zero] using
    W.operator_axpy i B t f W.zeroEntry (W.scaleEntry t f) (fun x _ => by simp [scaleEntry,zeroEntry])

private def signedValue (v : W.dcSpace) : SignedMeasure (Space (m+1)) :=
  W.positiveOperator i B v.property.choose - W.positiveOperator i B v.property.choose_spec.choose

private theorem signedValue_rep (v : W.dcSpace) (f g : W.Entry) (e : v.val=f.val-g.val) :
    W.signedValue i B v = W.positiveOperator i B f - W.positiveOperator i B g := by
  let r := v.property.choose
  let s := v.property.choose_spec.choose
  have eq : r.val-s.val=f.val-g.val := v.property.choose_spec.choose_spec.symm.trans e
  have fg : W.addEntry r g=W.addEntry f s := Subtype.ext (sub_eq_sub_iff_add_eq_add.mp eq)
  have measures := congrArg (W.positiveOperator i B) fg
  rw [W.operator_add,W.operator_add] at measures
  exact sub_eq_sub_iff_add_eq_add.mpr measures

/-- The signed local mixed measure obtained by subtraction in the first slot. -/
def mixedOperator : W.dcSpace →ₗ[ℝ] SignedMeasure (Space (m+1)) where
  toFun := W.signedValue i B
  map_add' x y := by
    obtain ⟨f,g,ex⟩ := x.property
    obtain ⟨p,q,ey⟩ := y.property
    have e : (x+y).val=(W.addEntry f p).val-(W.addEntry g q).val := by
      change x.val+y.val=(f.val+p.val)-(g.val+q.val); rw [ex,ey]; abel
    rw [W.signedValue_rep i B _ _ _ e,W.signedValue_rep i B x _ _ ex,W.signedValue_rep i B y _ _ ey,
      W.operator_add,W.operator_add]; abel
  map_smul' c x := by
    obtain ⟨f,g,ex⟩ := x.property
    change W.signedValue i B (c • x)=c • W.signedValue i B x
    rw [W.signedValue_rep i B x _ _ ex,smul_sub]
    by_cases hc : 0 ≤ c
    · let t : ℝ≥0 := ⟨c,hc⟩
      have e : (c • x).val=(W.scaleEntry t f).val-(W.scaleEntry t g).val := by
        change c • x.val=c • f.val-c • g.val; rw [ex,smul_sub]
      rw [W.signedValue_rep i B _ _ _ e,W.operator_scale,W.operator_scale]
      rfl
    · let t : ℝ≥0 := ⟨-c,by linarith⟩
      have e : (c • x).val=(W.scaleEntry t g).val-(W.scaleEntry t f).val := by
        change c • x.val=(-c) • g.val-(-c) • f.val; rw [ex,smul_sub,neg_smul,neg_smul]; abel
      rw [W.signedValue_rep i B _ _ _ e,W.operator_scale,W.operator_scale]
      change (-c) • W.positiveOperator i B g - (-c) • W.positiveOperator i B f = _
      ext A hA
      change (-c)*(W.positiveOperator i B g A)-(-c)*(W.positiveOperator i B f A) =
        c*(W.positiveOperator i B f A)-c*(W.positiveOperator i B g A)
      ring

@[simp] theorem mixedOperator_convex (f : W.Entry) :
    W.mixedOperator i B (W.ofEntry f) = (W.mass i (Fin.cons f B)).toSignedMeasure := by
  change W.signedValue i B _ = _
  rw [W.signedValue_rep i B (W.ofEntry f) f W.zeroEntry (by change f.val=f.val-0; simp),W.operator_zero,sub_zero]
  rfl

theorem mixedOperator_rep (v : W.dcSpace) (f g : W.Entry) (e : v.val=f.val-g.val) :
    W.mixedOperator i B v = (W.mass i (Fin.cons f B)).toSignedMeasure - (W.mass i (Fin.cons g B)).toSignedMeasure :=
  W.signedValue_rep i B v f g e

end AFEquality.Extrusion.MixedChartWindow
