/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledEnvelopeChart
import AFEquality.RulingGapStripFamilySheets

/-! Signed affine changes sending the marked point of the sheet patch to
the origin and transporting the whole sheet chord through every point. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric RuledQuadric
open scoped Topology

def sheetShiftLinear (a b e : ℝ) (sg : e=1 ∨ e= -1) : Space 3 ≃ₗ[ℝ] Space 3 where
  toFun x := xyz (x 0) (e*x 1) (b*x 0+a*e*x 1+e*x 2)
  invFun x := xyz (x 0) (e*x 1) (e*(x 2-b*x 0-a*x 1))
  left_inv x := by rcases sg with rfl|rfl <;> ext i <;> fin_cases i <;> simp <;> ring
  right_inv x := by rcases sg with rfl|rfl <;> ext i <;> fin_cases i <;> simp <;> ring
  map_add' x y := by ext i; fin_cases i <;> simp [PiLp.add_apply] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [PiLp.smul_apply] <;> ring

def sheetShift (a b e : ℝ) (sg : e=1 ∨ e= -1) : Space 3 ≃ᵃ[ℝ] Space 3 :=
  (sheetShiftLinear a b e sg).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ _ (gridPoint a b))

variable {a b e : ℝ} (sg : e=1 ∨ e= -1)

theorem sheetShift_apply (x) : sheetShift a b e sg x =
    xyz (a+x 0) (b+e*x 1) (a*b+b*x 0+a*e*x 1+e*x 2) := by
  ext i
  fin_cases i <;> simp [sheetShift,AffineEquiv.constVAdd,sheetShiftLinear,gridPoint,PiLp.add_apply] <;> ring

theorem sheetShift_continuous : Continuous (sheetShift a b e sg) := by
  have eq : ⇑(sheetShift a b e sg) = _ := funext (sheetShift_apply sg)
  rw [eq]
  unfold xyz
  fun_prop

theorem sheetShift_height (x) : height (sheetShift a b e sg x)=e*height x := by
  simp [sheetShift_apply,height]
  ring

theorem sheetShift_ruling (i : Fin 3) (x d : Space 3) :
    graphRulingDirection i (sheetShift a b e sg x) ((sheetShift a b e sg).linear d) ↔ graphRulingDirection i x d := by
  have der : (sheetShift a b e sg).linear d=xyz (d 0) (e*d 1) (b*d 0+a*e*d 1+e*d 2) := by rfl
  rw [sheetShift_apply,der]
  rcases sg with rfl|rfl <;> by_cases h : i=0 <;> simp [graphRulingDirection,h] <;>
    intro hz <;> rw [hz] <;> constructor <;> intro hd <;> nlinarith

/-- The recentered functions and heights obey the original uniform
estimates, while every chord transports by the derivative of the affine map. -/
theorem LocalRuledSheets.shift {N V : Set (Space 3)} {F : Space 3 → ℝ} {η : ℕ → (ℝ×ℝ) → ℝ} {K : ℝ}
    (sheets : LocalRuledSheets N F e η K) (inc : MapsTo (sheetShift a b e sg) V N) :
    LocalRuledSheets V (F ∘ sheetShift a b e sg) 1 (fun n z => e*η n (a+z.1,b+e*z.2)) K := by
  let T := sheetShift a b e sg
  let J (z : ℝ×ℝ) := (a+z.1,b+e*z.2)
  have coords (x) : sheetProjection (T x)=J (sheetProjection x) := by simp [T,J,sheetProjection,sheetShift_apply]
  have moves : MapsTo J (sheetProjection '' V) (sheetProjection '' N) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨T x,inc hx,coords x⟩
  have cJ : Continuous J := by unfold J; fun_prop
  have transfer (n x) (hx : x∈V) : x∈heightSheet V (fun z => e*η n (J z)) ↔ T x∈heightSheet N (η n) := by
    change (x∈V ∧ height x=e*η n (J (sheetProjection x))) ↔ (T x∈N ∧ height (T x)=η n (sheetProjection (T x)))
    rw [coords,show height (T x)=_ from sheetShift_height sg x,and_iff_right hx,and_iff_right (inc hx)]
    rcases sg with rfl|rfl <;> simp [eq_neg_iff_add_eq_zero,neg_eq_iff_add_eq_zero,add_comm]
  have send (x d : Space 3) (c : ℝ) : T (x+c • d)=T x+c • T.linear d := by simpa [add_comm] using T.map_vadd x (c • d)
  refine ⟨sheets.comparison_positive,fun n => continuousOn_const.mul ((sheets.continuous n).comp cJ.continuousOn moves),
    fun n z h => by simpa using sheets.side n _ (moves h),?_,?_,?_⟩
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε pos
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp sheets.small ε pos] with n good z hz
    have b := good _ (moves hz)
    rcases sg with rfl|rfl <;> simpa [Real.dist_eq,J] using b
  · intro n x hx
    obtain ⟨v,nv,only,chord⟩ := sheets.flat n (T x) ((transfer n x hx.1).mp hx)
    let u := T.linear.symm v
    have vu : T.linear u=v := T.linear.apply_symm_apply _
    refine ⟨u,fun z => nv (by rw [← vu,z,map_zero]),?_,?_⟩
    · rintro d ⟨t,pos,plus,minus,eq⟩
      have minusEq : T (x-t • d)=T x-t • T.linear d := by simpa only [sub_eq_add_neg,neg_smul] using send x d (-t)
      obtain ⟨c,hc⟩ := only (T.linear d) ⟨t,pos,send x d t ▸ inc plus,minusEq ▸ inc minus,by
        change F (T (x+t • d))+F (T (x-t • d))=2*F (T x) at eq
        rwa [send,minusEq] at eq⟩
      exact ⟨c,T.linear.injective (by rw [map_smul,vu,hc])⟩
    · intro c near
      apply (transfer n _ near).mpr
      have eq := (send x u c).trans (by rw [vu])
      rw [eq]
      exact chord c (eq ▸ inc near)
  · intro n x hx z hz
    have h := sheets.compare n _ (moves hx) _ (moves hz)
    rcases sg with rfl|rfl <;> simpa [J] using h

end AFEquality.Parabolic

