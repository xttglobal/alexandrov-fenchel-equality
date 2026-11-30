/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SheetDilation

/-! Quantitative interior bounds and conserved transverse bend for the
normalized potential in the anisotropic sheet coordinates. -/

noncomputable section
namespace AFEquality.Parabolic
open Set RuledQuadric

theorem grid_corners_contain_box {Z : Set (Space 3)} (cv : Convex ℝ Z) {L R : ℝ} (lp : 0<L) (rp : 0<R)
    (corners : ∀ s∈({-L,L}:Set ℝ), ∀ t∈({-R,R}:Set ℝ), gridPoint s t∈Z)
    {x : Space 3} (s : |x 0|≤L/4) (y : |x 1|≤R/4) (z : |x 2|≤L*R/4) : x∈Z := by
  let S : Fin 4 → ℝ := ![1,1,-1,-1]
  let T : Fin 4 → ℝ := ![1,-1,1,-1]
  let v (j : Fin 4) := gridPoint (S j*L) (T j*R)
  let w (j : Fin 4) := (1+S j*(x 0/L)+T j*(x 1/R)+S j*T j*(x 2/(L*R)))/4
  have norm {a C : ℝ} (cp : 0<C) (bd : |a|≤C/4) : |a/C|≤1/4 := by
    rw [abs_div,abs_of_pos cp,div_le_iff₀ cp]; linarith
  have X := abs_le.mp (norm lp s)
  have Y := abs_le.mp (norm rp y)
  have H := abs_le.mp (norm (mul_pos lp rp) z)
  have nn (j : Fin 4) : 0≤w j := by
    fin_cases j <;> simp [w,S,T] <;> linarith [X.1,X.2,Y.1,Y.2,H.1,H.2]
  have sum : ∑ j, w j = 1 := by simp [Fin.sum_univ_four,w,S,T]; ring
  have bar : ∑ j, w j • v j = x := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_four,w,v,S,T,gridPoint,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;>
      field_simp [lp.ne',rp.ne'] <;> ring
  rw [← bar]
  apply cv.sum_mem (fun j _ => nn j) sum
  intro j _
  apply corners <;> fin_cases j <;> simp [S,T]

def sheetNormalized (g : Space 3 → ℝ) (c δ : ℝ) (p : RuledSlope) (m : ℝ) (x : Space 3) :=
  sheetRemainder g c p (sheetDilation c δ x)/m

theorem sheetNormalized_convex {Ω V : Set (Space 3)} (vv : Convex ℝ V) {g : Space 3 → ℝ}
    (cg : ConvexOn ℝ Ω g) (c δ : ℝ) (hd : δ≠0) (p : RuledSlope) {m : ℝ} (mp : 0<m)
    (into : MapsTo (sheetDilation c δ) V Ω) : ConvexOn ℝ V (sheetNormalized g c δ p m) := by
  have cr : ConvexOn ℝ Ω (sheetRemainder g c p) :=
    (((cg.sub (p.toLinearMap.concaveOn cg.1)).add_const (p (gridPoint 0 c)-g (gridPoint 0 c)))).congr
      (fun x _ => by simp [sheetRemainder,map_sub]; ring)
  let M := sheetTransformation c δ hd
  have pos : V ⊆ domain M := fun x _ => (show 0 < weight M x by rw [show weight M x=1 from rfl]; exact zero_lt_one)
  have pull := convexOn_perspective M vv pos (fun x hx => by simpa only [M,chart_sheetTransformation] using into hx) cr
  apply (pull.smul (inv_nonneg.mpr mp.le)).congr
  intro x hx
  simp [M,sheetNormalized,smul_eq_mul,div_eq_inv_mul]

theorem sheetNormalized_control {Ω N V : Set (Space 3)} (inc : N ⊆ Ω) (vv : Convex ℝ V) {g : Space 3 → ℝ}
    (cg : ConvexOn ℝ Ω g) (aff : affineOnDoubleRulings N g) {c δ L R m C : ℝ} (hd : δ≠0)
    (lp : 0<L) (rp : 0<R) (mp : 0<m) {p : RuledSlope} (hp : p∈subgradOn Ω g (gridPoint 0 c))
    (into : MapsTo (sheetDilation c δ) V Ω)
    (patch : ∀ s∈({-L,L,0}:Set ℝ), ∀ t∈({c-δ*R,c+δ*R}:Set ℝ), gridPoint s t∈N)
    (corners : ∀ s∈({-L,L}:Set ℝ), ∀ t∈({-R,R}:Set ℝ), gridPoint s t∈V)
    (bend : lineBend (fun t => g (gridPoint 0 t)) (δ*R) c ≤ C*m)
    {x : Space 3} (s : |x 0|≤L/4) (y : |x 1|≤R/4) (z : |x 2|≤L*R/4) :
    x∈V ∧ 0≤sheetNormalized g c δ p m x ∧ sheetNormalized g c δ p m x≤2*C := by
  have cv := sheetNormalized_convex vv cg c δ hd p mp into
  have ends {s t} (hs : s∈({-L,L}:Set ℝ)) (ht : t∈({-R,R}:Set ℝ)) :
      sheetNormalized g c δ p m (gridPoint s t) ≤ 2*C := by
    have mem : c+δ*t∈({c-δ*R,c+δ*R}:Set ℝ) := by
      rcases ht with e|e
      · simp [e,sub_eq_add_neg]
      · simp [mem_singleton_iff.mp e]
    have lower := sheetRemainder_grid_corners inc aff hp patch hs mem
    unfold sheetNormalized
    rw [sheetDilation_grid,div_le_iff₀ mp]
    nlinarith only [lower,bend]
  have h := grid_corners_contain_box (cv.convex_le (2*C)) lp rp
    (fun s hs t ht => ⟨corners s hs t ht,ends hs ht⟩) s y z
  exact ⟨h.1,div_nonneg (sheetRemainder_nonneg hp (into h.1)) mp.le,h.2⟩

theorem sheetNormalized_unit_bend {g : Space 3 → ℝ} (c δ : ℝ) (p : RuledSlope) {m : ℝ} (hm : m≠0)
    (bend : lineBend (fun t => g (gridPoint 0 t)) δ c=m) :
    sheetNormalized g c δ p m (gridPoint 0 1)+sheetNormalized g c δ p m (gridPoint 0 (-1))-
      2*sheetNormalized g c δ p m (gridPoint 0 0)=1 := by
  have one := sheetRemainder_bend g c δ p
  simp only [sheetNormalized,sheetDilation_grid,mul_one,mul_neg,neg_mul,mul_zero,add_zero,← sub_eq_add_neg]
  have mid : sheetRemainder g c p (gridPoint 0 c)=0 := by simp [sheetRemainder]
  rw [mid,zero_div,mul_zero,sub_zero,← add_div,one,bend,div_self hm]

end AFEquality.Parabolic
