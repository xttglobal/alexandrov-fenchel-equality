/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledSegmentWidth

/-! Estimates for affine chords on the positive side of the
ruled piece. -/

noncomputable section
namespace AFEquality.Parabolic
open Set

def heightSlope (p v : Space 3) : ℝ := v 2-p 1*v 0-p 0*v 1

theorem height_along (p v : Space 3) (t : ℝ) :
    height (p+t • v)=height p+t*heightSlope p v-t^2*(v 0*v 1) := by
  simp [height,heightSlope,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

/-- The transverse component is at most h/T² and the height slope at most
2h/T. At distance bT along the line the height is at most (1+b)²h. -/
theorem signed_low_wall_chord {Ω N : Set (Space 3)} {f : Space 3 → ℝ}
    (cv : ConvexOn ℝ Ω f) (inc : N ⊆ Ω) (aff : affineOnDoubleRulings N f)
    (flat : doubleRulingFlats N f) {P : Space 3 →L[ℝ] ℝ} (p v : Space 3)
    (unit : ‖v‖=1) {T : ℝ} (pos : 0 < T)
    (s0 : |p 0| ≤ 8*T) (s1 : |p 1| ≤ 8*T)
    (σ : ℝ) (sign : |σ|=1)
    (endpoints : ∀ t ∈ ({-T,T} : Set ℝ), p+t • v ∈ contactSet Ω f P ∧ 0 ≤ σ*height (p+t • v))
    (patch : ∀ t ∈ Icc (-(64*T)) (64*T), ∀ s ∈ Icc (-(64*T)) (64*T), gridPoint s t ∈ N) :
    |v 1| * T^2 ≤ σ*height p ∧ |σ*heightSlope p v| * T ≤ 2*(σ*height p) ∧
    ∀ b : ℝ, 0 ≤ b → ∀ t : ℝ, |t| ≤ b*T → σ*height (p+t • v) ≤ (1+b)^2*(σ*height p) := by
  let a := σ*heightSlope p v
  let μ := σ*(v 0*v 1)
  let H := σ*height p
  have coord (j : Fin 3) : |v j| ≤ 1 := by simpa only [Real.norm_eq_abs,unit] using PiLp.norm_apply_le v j
  have mu : |μ| ≤ |v 1| := by
    dsimp only [μ]; rw [abs_mul,sign,one_mul,abs_mul]; simpa using
    mul_le_mul_of_nonneg_right (coord 0) (abs_nonneg (v 1))
  have E := endpoints T (by simp)
  have W := endpoints (-T) (by simp)
  have polynomial (t : ℝ) : σ*height (p+t • v)=H+t*a-t^2*μ := by
    rw [height_along]; dsimp only [H,a,μ]; ring
  have e := polynomial T
  have w : σ*height (p+-T • v)=H-T*a-T^2*μ := by rw [polynomial]; ring
  have absHeight (z : Space 3) : |σ*height z|=|height z| := by rw [abs_mul,sign,one_mul]
  have limit : -(T^2*μ) ≤ T^2*|v 1| := by
    have neg := (neg_le_abs μ).trans mu
    linarith only [mul_le_mul_of_nonneg_left neg (sq_nonneg T)]
  let h := 2*H+2*T^2*|v 1|
  have smallE : |height (p+T • v)| ≤ h := by rw [← absHeight,abs_of_nonneg E.2]; dsimp only [h]; linarith only [W.2,e,w,limit]
  have smallW : |height (p+-T • v)| ≤ h := by rw [← absHeight,abs_of_nonneg W.2]; dsimp only [h]; linarith only [E.2,e,w,limit]
  have shift (j : Fin 3) (h : |p j| ≤ 8*T) (t : ℝ) (ht : |t| ≤ T) : |(p+t • v) j| ≤ 9*T := by
    change |p j+t*v j| ≤ 9*T
    have bound := mul_le_mul ht (coord j) (abs_nonneg (v j)) pos.le
    rw [← abs_mul,mul_one] at bound
    linarith only [h,bound,abs_add_le (p j) (t*v j)]
  have E0 := shift 0 s0 T (by rw [abs_of_pos pos])
  have W0 := shift 0 s0 (-T) (by rw [abs_neg,abs_of_pos pos])
  have E1 := shift 1 s1 T (by rw [abs_of_pos pos])
  have W1 := shift 1 s1 (-T) (by rw [abs_neg,abs_of_pos pos])
  have iE := abs_le.mp E1
  have iW := abs_le.mp W1
  have width := double_contact_segment_width cv inc aff flat W.1 E.1 (L := 64*T) (by positivity)
    (by linarith only [W0,pos]) (by linarith only [E0,pos]) smallW smallE (fun t ht => patch t
      (uIcc_subset_Icc ⟨by linarith only [iW.1,pos],by linarith only [iW.2,pos]⟩
        ⟨by linarith only [iE.1,pos],by linarith only [iE.2,pos]⟩ ht))
  have diff : (p+T • v) 1-(p+-T • v) 1=(2*T)*v 1 := by change p 1+T*v 1-(p 1+-T*v 1)=_; ring
  rw [diff,abs_mul,abs_of_pos (by positivity : 0 < 2*T),le_div_iff₀ (by positivity)] at width
  have first : |v 1| * T^2 ≤ H := by dsimp only [h] at width; linarith only [width]
  have second : |a| * T ≤ 2*H := by
    rw [← abs_of_pos pos,← abs_mul]
    apply abs_le.mpr
    constructor <;> linarith only [E.2,W.2,e,w,limit,first]
  refine ⟨first,second,?_⟩
  intro b hb t ht
  rw [polynomial]
  have lin : t*a ≤ b*(2*H) := (le_abs_self _).trans (by
    rw [abs_mul]
    calc |t| * |a| ≤ (b*T)*|a| := mul_le_mul_of_nonneg_right ht (abs_nonneg a)
         _ = b*(|a| * T) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left second hb)
  have quad : -(t^2*μ) ≤ b^2*H := by
    have sqle : t^2 ≤ (b*T)^2 := by simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg t) (mul_nonneg hb pos.le)).mpr ht
    calc -(t^2*μ) ≤ t^2*|v 1| := by
           linarith only [mul_le_mul_of_nonneg_left ((neg_le_abs μ).trans mu) (sq_nonneg t)]
         _ ≤ (b*T)^2*|v 1| := mul_le_mul_of_nonneg_right sqle (abs_nonneg _)
         _ = b^2*(|v 1| * T^2) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left first (sq_nonneg b)
  change H+t*a-t^2*μ ≤ (1+b)^2*H
  linarith only [lin,quad]

/-- The transverse component is at most h/T² and the height slope at most
2h/T. At distance bT along the line the height is at most (1+b)²h. -/
theorem low_wall_chord {Ω N : Set (Space 3)} {f : Space 3 → ℝ}
    (cv : ConvexOn ℝ Ω f) (inc : N ⊆ Ω) (aff : affineOnDoubleRulings N f)
    (flat : doubleRulingFlats N f) {P : Space 3 →L[ℝ] ℝ} (p v : Space 3)
    (unit : ‖v‖=1) {T : ℝ} (pos : 0 < T)
    (s0 : |p 0| ≤ 8*T) (s1 : |p 1| ≤ 8*T)
    (endpoints : ∀ t ∈ ({-T,T} : Set ℝ), p+t • v ∈ contactSet Ω f P ∧ 0 ≤ height (p+t • v))
    (patch : ∀ t ∈ Icc (-(64*T)) (64*T), ∀ s ∈ Icc (-(64*T)) (64*T), gridPoint s t ∈ N) :
    |v 1| * T^2 ≤ height p ∧ |heightSlope p v| * T ≤ 2*height p ∧
    ∀ b : ℝ, 0 ≤ b → ∀ t : ℝ, |t| ≤ b*T → height (p+t • v) ≤ (1+b)^2*height p := by
  simpa only [one_mul] using signed_low_wall_chord cv inc aff flat p v unit pos s0 s1 1 (by norm_num)
    (fun t ht => ⟨(endpoints t ht).1,by simpa using (endpoints t ht).2⟩) patch

end AFEquality.Parabolic
