/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ParabolicWidth

/-! A disc has at most two distinct full supporting chords of a single
convex set at distance less than half its radius from its center.
Coordinates are normalized by the radius of the disc. -/

noncomputable section
namespace AFEquality.Parabolic
open Set
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The entire sphere section belongs to the set and its hyperplane
supports the set, in coordinates centered at the disc center. -/
structure FullSupportingChord (C : Set E) (n : E) (a : ℝ) : Prop where
  unit : ‖n‖=1
  near : |a| < 1/2
  face : ∀ z : E, ‖z‖=1 → ⟪n,z⟫=a → z ∈ C
  bound : ∀ z ∈ C, ⟪n,z⟫ ≤ a

private theorem cap_cross {γ a : ℝ} (lo : -(1/2) ≤ γ) (hi : γ < 1) (ha : |a| < 1/2) :
    a*(1-γ) < Real.sqrt (1-a^2)*Real.sqrt (1-γ^2) := by
  have sides := abs_lt.mp ha
  have c : 0 < 1-γ^2 := by nlinarith only [mul_pos (sub_pos.mpr hi) (show 0 < 1+γ by linarith)]
  have b : a^2 < 1/4 := by
    nlinarith only [mul_pos (show 0 < 1/2+a by linarith only [sides.1]) (sub_pos.mpr sides.2)]
  have bs := Real.sq_sqrt (show 0 ≤ 1-a^2 by linarith)
  have cs := Real.sq_sqrt c.le
  have rpos := mul_pos (Real.sqrt_pos.mpr (by linarith : 0 < 1-a^2)) (Real.sqrt_pos.mpr c)
  have expanded : (1-a^2)*(1-γ^2)-(a*(1-γ))^2 = (1-γ)*(1+γ-2*a^2) := by ring
  have gt := mul_pos (sub_pos.mpr hi) (show 0 < 1+γ-2*a^2 by linarith)
  have eq : (Real.sqrt (1-a^2)*Real.sqrt (1-γ^2))^2=(1-a^2)*(1-γ^2) := by rw [mul_pow,bs,cs]
  by_contra! wrong
  have bad := (sq_le_sq₀ rpos.le (rpos.le.trans wrong)).mpr wrong
  nlinarith only [bad,eq,expanded,gt]

private theorem disjoint_chord_cosine {C : Set E} {n w : E} {a b : ℝ}
    (N : FullSupportingChord C n a) (W : FullSupportingChord C w b)
    (diff : n ≠ w) (ord : a ≤ b) : ⟪n,w⟫ < -(1/2) := by
  let γ := ⟪n,w⟫
  have nw : ⟪w,n⟫=γ := real_inner_comm ..
  have nn : ⟪n,n⟫=1 := inner_self_eq_one_of_norm_eq_one N.unit
  have ww : ⟪w,w⟫=1 := inner_self_eq_one_of_norm_eq_one W.unit
  have high : γ < 1 := by
    have h := norm_sub_sq_real n w
    rw [N.unit,W.unit] at h
    nlinarith only [h,sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr diff))]
  by_contra! low
  have c : 0 < 1-γ^2 := by nlinarith only [mul_pos (sub_pos.mpr high) (show 0 < 1+γ by linarith only [low])]
  let s := Real.sqrt (1-γ^2)
  let e := s⁻¹ • (n-γ • w)
  have hs : 0 < s := Real.sqrt_pos.mpr c
  have sq : s^2=1-γ^2 := Real.sq_sqrt c.le
  have we : ⟪w,e⟫=0 := by simp only [e,real_inner_smul_right,inner_sub_right,nw,ww,mul_one,sub_self,mul_zero]
  have ne : ⟪n,e⟫=s := by
    dsimp only [e]; rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,nn]
    change s⁻¹*(1-γ*γ)=s
    rw [← pow_two,← sq,pow_two,← mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]
  have ee : ⟪e,e⟫=1 := by
    change ⟪s⁻¹ • (n-γ • w),e⟫=1
    rw [real_inner_smul_left,inner_sub_left,real_inner_smul_left]
    rw [ne,we,mul_zero,sub_zero,inv_mul_cancel₀ hs.ne']
  let t := Real.sqrt (1-b^2)
  let z := b • w+t • e
  have limits := abs_lt.mp W.near
  have bs : 0 ≤ 1-b^2 := by
    nlinarith only [mul_pos (by linarith only [limits.1] : 0 < 1+b) (by linarith only [limits.2] : 0 < 1-b)]
  have t2 : t^2=1-b^2 := Real.sq_sqrt bs
  have wz : ⟪w,z⟫=b := by simp only [z,inner_add_right,real_inner_smul_right,we,ww,mul_one,mul_zero,add_zero]
  have ew : ⟪e,w⟫=0 := (real_inner_comm ..).trans we
  have ez : ⟪e,z⟫=t := by simp only [z,inner_add_right,real_inner_smul_right,ew,ee,mul_zero,mul_one,zero_add]
  have unit : ‖z‖=1 := by
    have h : ⟪z,z⟫=b*b+t*t := by
      calc ⟪z,z⟫ = b*⟪w,z⟫+t*⟪e,z⟫ := by
             change ⟪b • w+t • e,z⟫=_
             rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
           _ = _ := by rw [wz,ez]
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith only [norm_nonneg z,h,t2]
  have contra := N.bound z (W.face z unit wz)
  change ⟪n,b • w+t • e⟫ ≤ a at contra
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,ne] at contra
  have strict : b*(1-γ) < t*s := cap_cross low high W.near
  change b*γ+t*s ≤ a at contra
  linarith

theorem cannot_have_three_nearby_chords {C : Set E} (n : Fin 3 → E) (a : Fin 3 → ℝ)
    (chords : ∀ j, FullSupportingChord C (n j) (a j)) (distinct : Function.Injective n) : False := by
  have pair {j k : Fin 3} (diff : j ≠ k) : ⟪n j,n k⟫ < -(1/2) := by
    rcases le_total (a j) (a k) with ord | ord
    · exact disjoint_chord_cosine (chords j) (chords k) (distinct.ne diff) ord
    · rw [real_inner_comm]
      exact disjoint_chord_cosine (chords k) (chords j) (distinct.ne diff.symm) ord
  have h := norm_add_sq_real (n 0+n 1) (n 2)
  rw [norm_add_sq_real (n 0) (n 1),inner_add_left,(chords 0).unit,(chords 1).unit,(chords 2).unit] at h
  linarith only [h,sq_nonneg ‖n 0+n 1+n 2‖,pair (by decide : (0:Fin 3) ≠ 1),
    pair (by decide : (0:Fin 3) ≠ 2),pair (by decide : (1:Fin 3) ≠ 2)]

end AFEquality.Parabolic
