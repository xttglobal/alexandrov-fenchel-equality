/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SheetContactVessel
import AFEquality.SheetDilation
import AFEquality.LocalMixedMeasure

/-! Transport of slope saturations under the invertible anisotropic
sheet changes of variables, including restriction to a smaller open domain. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter
open scoped Topology

def sheetLinear (c δ : ℝ) (hd : δ≠0) : Space 3 ≃ₗ[ℝ] Space 3 where
  toFun x := xyz (x 0) (δ*x 1) (c*x 0+δ*x 2)
  invFun x := xyz (x 0) (x 1/δ) ((x 2-c*x 0)/δ)
  left_inv x := by ext j; fin_cases j <;> simp <;> field_simp <;> ring
  right_inv x := by ext j; fin_cases j <;> simp <;> field_simp <;> ring
  map_add' x y := by ext j; fin_cases j <;> simp [PiLp.add_apply] <;> ring
  map_smul' a x := by ext j; fin_cases j <;> simp [PiLp.smul_apply] <;> ring

theorem sheetDilation_sub (c δ : ℝ) (hd : δ≠0) (x y : Space 3) :
    sheetDilation c δ x-sheetDilation c δ y=sheetLinear c δ hd (x-y) := by
  ext j
  fin_cases j <;> simp [sheetDilation,sheetLinear,PiLp.sub_apply] <;> ring

theorem sheetDilation_continuous (c δ : ℝ) : Continuous (sheetDilation c δ) := by
  unfold sheetDilation xyz; fun_prop

theorem sheetDilation_surjective (c δ : ℝ) (hd : δ≠0) : Function.Surjective (sheetDilation c δ) := by
  intro y
  refine ⟨xyz (y 0) ((y 1-c)/δ) ((y 2-c*y 0)/δ),?_⟩
  ext j
  fin_cases j <;> simp [sheetDilation] <;> field_simp <;> ring

theorem convexOn_sheetDilation {Ω V : Set (Space 3)} (vc : Convex ℝ V) {f : Space 3 → ℝ}
    (cf : ConvexOn ℝ Ω f) (c δ : ℝ) (hd : δ≠0) (into : MapsTo (sheetDilation c δ) V Ω) :
    ConvexOn ℝ V (f ∘ sheetDilation c δ) := by
  let M := sheetTransformation c δ hd
  have pull := RuledQuadric.convexOn_perspective M vc (fun x _ => (show 0<RuledQuadric.weight M x from zero_lt_one))
    (fun x hx => by simpa only [M,chart_sheetTransformation] using into hx) cf
  exact pull.congr (fun x _ => perspective_sheetTransformation c δ hd f x)

/-- A contact found using any supporting slope of the pullback on a smaller
chart gives a contact on the original convexity domain through the mapped core. -/
theorem contactVessel_sheetDilation {Ω V C : Set (Space 3)} (op : IsOpen Ω) (ov : IsOpen V)
    (vc : Convex ℝ V) {f : Space 3 → ℝ} (cf : ConvexOn ℝ Ω f) (c δ : ℝ) (hd : δ≠0)
    (into : MapsTo (sheetDilation c δ) V Ω) (sub : C⊆V) {x : Space 3}
    (hit : x∈contactVessel V C (f ∘ sheetDilation c δ)) :
    sheetDilation c δ x∈contactVessel Ω (sheetDilation c δ '' C) f := by
  let P := sheetDilation c δ
  let O := P ⁻¹' Ω
  have co := sheetDilation_continuous c δ
  have combo (x y : Space 3) (a b : ℝ) (sum : a+b=1) : P (a • x+b • y)=a • P x+b • P y := by
    ext j
    fin_cases j <;> simp [P,sheetDilation,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;>
      nlinarith only [congrArg (fun z : ℝ => z*c) sum]
  have domain : Convex ℝ O := by
    intro x hx y hy a b ha hb h
    change P (a • x+b • y)∈Ω
    rw [combo x y a b h]
    exact cf.1 hx hy ha hb h
  have big := convexOn_sheetDilation domain cf c δ hd (fun _ h => h)
  have small := convexOn_sheetDilation vc cf c δ hd into
  obtain ⟨xv,p,hp,y,yc,hy⟩ := hit
  let e := (sheetLinear c δ hd).toContinuousLinearEquiv
  let q := p.comp e.symm.toContinuousLinearMap
  have send {z : Space 3} (zv : z∈V) (hz : p∈subgradOn V (f ∘ P) z) : q∈subgradOn Ω f (P z) := by
    have eq := subgradOn_eq_of_eventuallyEq ov (op.preimage co) small big zv (into zv) (EventuallyEq.rfl)
    rw [eq] at hz
    intro w hw
    obtain ⟨u,rfl⟩ := sheetDilation_surjective c δ hd w
    have cond := hz u hw
    have der : q (P u-P z)=p (u-z) := by
      rw [show P u-P z=e (u-z) from sheetDilation_sub c δ hd u z]; simp [q]
    rw [der]
    exact cond
  exact ⟨into xv,q,send xv hp,P y,mem_image_of_mem _ yc,send (sub yc) hy⟩

end AFEquality.Parabolic
