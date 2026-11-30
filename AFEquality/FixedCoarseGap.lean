/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CoarseInterpolation
import AFEquality.PrimitiveCentering
import AFEquality.FacetGap
import AFEquality.DeficientSupport

/-! A weak inequality uniform over refinements of a fixed coarse simple frame. -/

noncomputable section
namespace AFEquality.FacetMatrix.SimpleFacetChart
open Set Finset MeasureTheory Matrix
open scoped Matrix NNReal
variable {m : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem frame_positive (A : SimpleFacetChart (m+3) ι) (C : Fin (m+1) → Body (m+3))
    (essential : EssentialCollection C) : 0 < afVolume A.body A.body C := by
  have full : (interior (A.body : Set (Space (m+3)))).Nonempty := ⟨_,A.centered⟩
  apply (mixedVolume_pos_iff_essentialCollection _).mpr
  apply (essentialCollection_cons_full_iff (le_refl _) _ full _).mpr
  exact (essentialCollection_cons_full_iff (by omega) _ full _).mpr essential

private theorem frame_mass_nonneg (A : SimpleFacetChart (m+3) ι) (b : A.Basis)
    (H : Body (m+3)) (D : Fin m → Body (m+3)) (P : Body (m+3))
    (rp : faceRefines A.body P) (i : ι) : 0 ≤ (A.mixedMatrix b H D *ᵥ A.heights P) i := by
  rw [A.mixedMatrix_heights b H D P rp]
  exact div_nonneg (afVolume_nonneg_of_measure (mixedAreaMeasure_represents _) _) (by positivity)

private theorem shell_cross_comparison (M : Matrix ι ι ℝ) (sym : M.IsSymm) (R S : ι → ℝ)
    (r : ∀ i, 1 ≤ R i ∧ R i ≤ 2) (s : ∀ i, 1 ≤ S i ∧ S i ≤ 2)
    (rm : ∀ i, 0 ≤ (M *ᵥ R) i) (sm : ∀ i, 0 ≤ (M *ᵥ S) i) :
    (S ⬝ᵥ (M *ᵥ R))^2 ≤ 16*(S ⬝ᵥ (M *ᵥ S))*(R ⬝ᵥ (M *ᵥ R)) := by
  have bound (x y w : ι → ℝ) (hx : ∀ i, x i ≤ 2) (hy : ∀ i, 1 ≤ y i)
      (hw : ∀ i, 0 ≤ w i) : x ⬝ᵥ w ≤ 2*(y ⬝ᵥ w) := by
    unfold dotProduct
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hx i,hy i]) (hw i)
  have sr := bound S R _ (fun i => (s i).2) (fun i => (r i).1) rm
  have rs := bound R S _ (fun i => (r i).2) (fun i => (s i).1) sm
  have swap : R ⬝ᵥ (M *ᵥ S) = S ⬝ᵥ (M *ᵥ R) := by
    simpa only [sym.eq] using dotProduct_transpose_mulVec M R S
  rw [swap] at rs
  have nn : 0 ≤ S ⬝ᵥ (M *ᵥ R) := sum_nonneg fun i _ => mul_nonneg (zero_le_one.trans (s i).1) (rm i)
  have rr : 0 ≤ R ⬝ᵥ (M *ᵥ R) := sum_nonneg fun i _ => mul_nonneg (zero_le_one.trans (r i).1) (rm i)
  nlinarith only [mul_le_mul rs sr nn (nn.trans rs),mul_nonneg (by linarith only [nn,rs] : 0 ≤ S ⬝ᵥ (M *ᵥ S)) rr]

set_option maxHeartbeats 1200000 in
/-- For a fixed essential polytopal tuple and a fixed coarse frame around
the ball, one constant controls all finer frames in the same shell. The
approximant is a signed polytopal difference with zero area. -/
theorem fixed_coarse_weak_inequality (S : SimpleFacetChart (m+3) κ) (bs : S.Basis)
    (H : Body (m+3)) (D : Fin m → Body (m+3))
    (hH : IsPolytope H) (hD : ∀ i, IsPolytope (D i))
    (rH : faceRefines S.body H) (rD : ∀ i, faceRefines S.body (D i))
    (ess : EssentialCollection (Fin.cons H D))
    (shellS : ∀ u : Sphere (m+3), 1 ≤ h S.body u.val ∧ h S.body u.val ≤ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ι : Type) [ft : Fintype ι] [de : DecidableEq ι]
      (A : SimpleFacetChart (m+3) ι) (ba : A.Basis) (ref : faceRefines A.body S.body)
      (shellA : ∀ u : Sphere (m+3), 1 ≤ h A.body u.val ∧ h A.body u.val ≤ 2)
      (y : ι → ℝ), let M := A.mixedMatrix ba H D
      y ⬝ᵥ (M *ᵥ A.heights A.body) = 0 →
      ∃ P Q : Body (m+3), IsPolytope P ∧ IsPolytope Q ∧ faceRefines S.body P ∧ faceRefines S.body Q ∧
        quadraticArea D P H = quadraticArea D Q H ∧
        ∑ i, (y i-(A.heights P-A.heights Q) i)^2*(M *ᵥ A.heights A.body) i ≤ c*(-(y ⬝ᵥ (M *ᵥ y))) := by
  let N := S.mixedMatrix bs H D
  let sh := S.heights S.body
  let w := N *ᵥ sh
  have wn j : 0 ≤ w j := S.frame_mass_nonneg bs H D _ (.refl _) j
  have pos := S.frame_positive _ ess
  obtain ⟨δ,dpos,gap⟩ := exists_primitive_matrix_gap N (S.mixedMatrix_symmetric bs H D hH hD rH rD) sh
    (fun x hx => by
      have v := S.mixedMatrix_primitive_rigidity bs H D hH hD rH rD S.body S.poly (.refl _) pos x hx
      exact ⟨v.1,v.2.mp⟩)
  let W := ∑ j, w j
  have Wnn : 0 ≤ W := sum_nonneg fun j _ => wn j
  refine ⟨18*(32*W/δ+60)+6,by positivity,?_⟩
  intro ι ft de A ba ref shellA y M py
  let R := A.heights A.body
  let T := A.heights S.body
  let B (x z : ι → ℝ) := x ⬝ᵥ (M *ᵥ z)
  let E := -B y y
  have sym : M.IsSymm := A.mixedMatrix_symmetric ba H D hH hD (ref.trans rH) (fun i => ref.trans (rD i))
  have pair (P Q : Body (m+3)) (pQ : IsPolytope Q) (rQ : faceRefines A.body Q) :
      B (A.heights P) (A.heights Q) = afVolume P Q (Fin.cons H D) :=
    A.mixedMatrix_heights_pair ba H D hH hD (ref.trans rH) (fun i => ref.trans (rD i)) P Q pQ rQ
  have rpos : 0 < B R R := (pair _ _ A.poly (.refl _)).symm ▸ A.frame_positive _ ess
  have tpos : 0 < B T T := (pair _ _ S.poly ref).symm ▸ pos
  have nonpos (x) (hx : B x R = 0) : B x x ≤ 0 :=
    (A.mixedMatrix_primitive_rigidity ba H D hH hD (ref.trans rH) (fun i => ref.trans (rD i))
      A.body A.poly (.refl _) (A.frame_positive _ ess) x hx).1
  obtain ⟨a,center,shift,energy⟩ := primitive_centering_estimate M sym R T rpos tpos
    (shell_cross_comparison M sym R T (fun i => shellA (A.normal i)) (fun i => shellS (A.normal i))
      (A.frame_mass_nonneg ba H D _ (.refl _)) (A.frame_mass_nonneg ba H D _ ref)) nonpos y py
  obtain ⟨Y,Z,_,_,_,_,yz⟩ := A.realize_heights y
  let f := sphereSupport Y-sphereSupport Z
  let f₀ := f-a • sphereSupport S.body
  have fy : A.samples f = y := yz
  have cy : A.samples f₀ = y-a • T := by change A.samples f-a • T = _; rw [fy]
  have action := S.coarse_interpolation_action A bs ba ref H D hH hD rH rD pos f₀ (cy ▸ center)
  obtain ⟨r,ker,dist⟩ := gap _ action.1
  obtain ⟨P,Q,pP,pQ,rP,rQ,rep⟩ := S.realize_heights r
  let g := sphereSupport P-sphereSupport Q
  have gr : S.samples g = r := rep
  have nullArea := (S.mixedMatrix_kernel_iff_area bs H D hH hD rH rD P Q pP pQ rP rQ).mp (rep ▸ ker)
  refine ⟨P,Q,pP,pQ,rP,rQ,nullArea,?_⟩
  have nullFine : M *ᵥ A.samples g = 0 :=
    (A.mixedMatrix_kernel_iff_area ba H D hH hD (ref.trans rH) (fun i => ref.trans (rD i))
      P Q pP pQ (ref.trans rP) (ref.trans rQ)).mpr nullArea
  have swap : A.samples g ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ A.samples g) := by
    simpa only [sym.eq] using dotProduct_transpose_mulVec M (A.samples g) y
  have same : B (y-A.samples g) (y-A.samples g) = B y y := by
    simp only [B,mulVec_sub,nullFine,sub_zero,sub_dotProduct,swap,dotProduct_zero]
  let x := S.samples f₀
  have err : δ*‖x-r‖^2 ≤ 16*E := by
    have h := action.2
    rw [cy] at h
    linarith only [dist,h,energy]
  have ch : B T T = sh ⬝ᵥ w := (pair _ _ S.poly ref).trans
    (S.mixedMatrix_heights_pair bs H D hH hD rH rD _ _ S.poly (.refl _)).symm
  have bound : ∑ j, (S.samples f j-r j)^2*w j ≤ 2*‖x-r‖^2*W + 4*a^2*(sh ⬝ᵥ w) := by
    simp only [W,dotProduct,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro j _
    have lo := (shellS (S.normal j)).1
    have hi := (shellS (S.normal j)).2
    have decomp : S.samples f j-r j = (x-r) j+a*sh j := by
      change _ = (S.samples f j-a*sh j-r j)+a*sh j
      ring
    have n := norm_le_pi_norm (x-r) j
    have n2 : ((x-r) j)^2 ≤ ‖x-r‖^2 := by
      simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) n 2
    have h2 : (sh j)^2 ≤ 2*sh j := by
      have nn : 0 ≤ sh j := zero_le_one.trans lo
      simpa only [sq] using mul_le_mul_of_nonneg_right (show sh j ≤ 2 from hi) nn
    rw [decomp]
    have elt : ((x-r) j+a*sh j)^2 ≤ 2*‖x-r‖^2+4*a^2*sh j := by
      nlinarith only [sq_nonneg ((x-r) j-a*sh j),n2,mul_le_mul_of_nonneg_left h2 (sq_nonneg a)]
    linarith only [mul_le_mul_of_nonneg_right elt (wn j)]
  let F := (f-g)^2
  have transMass := (A.integral_chart_mass ba H D S.body hH hD S.poly (ref.trans rH)
    (fun i => ref.trans (rD i)) ref F).symm.trans (S.integral_chart_mass bs H D S.body hH hD S.poly rH rD (.refl _) F)
  change (∑ i, (A.samples f i-A.samples g i)^2*(M *ᵥ T) i) = ∑ j, (S.samples f j-S.samples g j)^2*w j at transMass
  rw [fy,gr] at transMass
  have pic := S.coarse_picone_comparison A ba ref H D hH hD rH rD shellS shellA (y-A.samples g)
  change (∑ i, (y i-A.samples g i)^2*(M *ᵥ R) i) ≤
    18*(∑ i, (y i-A.samples g i)^2*(M *ᵥ T) i)-6*B (y-A.samples g) (y-A.samples g) at pic
  rw [same,transMass] at pic
  change a^2*B T T ≤ 15*E at shift
  rw [ch] at shift
  have scaled := mul_le_mul_of_nonneg_right ((le_div_iff₀ dpos).mpr (by linarith only [err]) :
    ‖x-r‖^2 ≤ 16*E/δ) Wnn
  change (∑ i, (y i-A.samples g i)^2*(M *ᵥ R) i) ≤ (18*(32*W/δ+60)+6)*E
  have pic' : (∑ i, (y i-A.samples g i)^2*(M *ᵥ R) i) ≤ 18*(∑ j, (S.samples f j-r j)^2*w j)+6*E := by linarith only [pic]
  simp only [div_eq_mul_inv] at scaled ⊢
  linarith only [pic',bound,shift,scaled]

end AFEquality.FacetMatrix.SimpleFacetChart
