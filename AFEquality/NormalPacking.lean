/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NormalStrata
import AFEquality.BoundaryProjection
import AFEquality.EuclideanPacking

/-! The packing dimension of a compact stratum of points with r independent
normal directions is bounded by n−r. -/
noncomputable section
namespace AFEquality
open Set Metric MeasureTheory
open scoped RealInnerProductSpace Pointwise
variable {m n : ℕ}

private theorem exposed_positive_combination (K : Body n) {x : Space n} (hx : x ∈ K)
    {w : Fin m → Space n} (h : ∀ i, x ∈ exposedFace K (w i))
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) :
    x ∈ exposedFace K (Fintype.linearCombination ℝ w a) := by
  let z := Fintype.linearCombination ℝ w a
  refine ⟨hx,(le_support K (innerSL ℝ z) hx).antisymm ((support_le K (innerSL ℝ z)).mpr ?_)⟩
  intro y hy
  change ⟪Fintype.linearCombination ℝ w a,y⟫ ≤ ⟪Fintype.linearCombination ℝ w a,x⟫
  simp only [Fintype.linearCombination_apply,sum_inner,real_inner_smul_left]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (ha i)
  rw [(h i).2]
  exact le_support K (innerSL ℝ (w i)) hy

private theorem separated_grid_coordinate {N : ℕ} {a b : Fin m → Fin N} (hne : a ≠ b) :
    ∃ i, 1 ≤ |((a i).val:ℝ) - (b i).val| := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  refine ⟨i,?_⟩
  have hh : (a i).val ≠ (b i).val := fun e => hi (Fin.ext e)
  rcases lt_or_gt_of_ne hh with h | h
  · have hh' : ((a i).val : ℝ)+1 ≤ (b i).val := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hh' : ((b i).val : ℝ)+1 ≤ (a i).val := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- At integer scale N, each separated foot contributes N^m exterior points
in a bounded ball after magnification by N. -/
theorem normalStratum_net (K : Body n) (m j : ℕ) (hm : m ≤ n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (N : ℕ), 0 < N → ∃ F : Finset (Space n),
      (F.card : ℝ) ≤ A*(N:ℝ)^(n-m) ∧
      ∀ x ∈ normalStratum K m j, ∃ y ∈ F, dist x y ≤ 2/(N:ℝ) := by
  classical
  obtain ⟨R,hR,hbound⟩ := K.isCompact.isBounded.exists_pos_norm_le
  let J : ℝ := j+1
  have hJ : 0 < J := by dsimp [J]; positivity
  have hJ₁ : 1 ≤ J := by dsimp [J]; linarith [show 0 ≤ (j:ℝ) by positivity]
  let q := 1/(4*J)
  have hq : 0 < q := by dsimp [q]; positivity
  let H := R + m*J + q
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨H^n/q^n,by positivity,?_⟩
  intro N hN
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hN₁ : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hs : 0 < 1/(N:ℝ) := by positivity
  obtain ⟨F,hF,hsep,hcover⟩ := exists_finite_separated_net (isCompact_normalStratum K m j) hs
  refine ⟨F,?_,fun x hx => ?_⟩
  case refine_2 => simpa only [div_eq_mul_inv,one_mul] using hcover x hx
  choose w wh whface wlo using fun x : F => (hF x.property).2
  let coeff (a : Fin m → Fin N) := fun i => ((a i).val:ℝ)
  let p (x : F) (a : Fin m → Fin N) := (N:ℝ) • x.val + Fintype.linearCombination ℝ (w x) (coeff a)
  let Q := (N:ℝ) • K
  have proj (x : F) (a : Fin m → Fin N) : metricProjection Q (p x a) = (N:ℝ) • x.val := by
    have hface := exposed_positive_combination K (hF x.property).1 (whface x) (coeff a)
      (fun i => Nat.cast_nonneg _)
    have hp : (N:ℝ) • x.val ∈ exposedFace Q (Fintype.linearCombination ℝ (w x) (coeff a)) := by
      rw [show Q = (N:ℝ) • K from rfl,exposedFace_smul_body K _ hN']
      exact smul_mem_smul_set hface
    simpa only [p,one_smul] using metricProjection_of_exposed_ray Q hp (t := 1) zero_le_one
  have bound (x : F) (a : Fin m → Fin N) : ‖p x a‖ ≤ N*(R+m*J) := by
    have h₁ : ‖(N:ℝ) • x.val‖ ≤ N*R := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hN'.le]
      exact mul_le_mul_of_nonneg_left (hbound x.val (hF x.property).1) hN'.le
    have h₂ (i : Fin m) : ‖coeff a i • w x i‖ ≤ N*J := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      have ha : coeff a i ≤ (N:ℝ) := by
        change ((a i).val:ℝ) ≤ N
        exact_mod_cast (a i).isLt.le
      exact mul_le_mul ha (wh x i) (norm_nonneg _) hN'.le
    have hsum := (norm_sum_le (Finset.univ : Finset (Fin m)) _).trans
      (Finset.sum_le_sum fun i _ => h₂ i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    exact (norm_add_le _ _).trans (by
      change ‖(N:ℝ) • x.val‖ + ‖∑ i, coeff a i • w x i‖ ≤ _
      linarith)
  have sep (a b : F × (Fin m → Fin N)) (hab : a ≠ b) :
      q+q < dist (p a.1 a.2) (p b.1 b.2) := by
    have hqJ : 2*q*J = 1/2 := by dsimp [q]; field_simp; ring
    by_cases he : a.1 = b.1
    · have hn : a.2 ≠ b.2 := fun h => hab (Prod.ext he h)
      obtain ⟨i,hi⟩ := separated_grid_coordinate hn
      have h := wlo b.1 (coeff a.2 - coeff b.2) i
      change |coeff a.2 i-coeff b.2 i| ≤ J*‖Fintype.linearCombination ℝ (w b.1) (coeff a.2 - coeff b.2)‖ at h
      change 1 ≤ |coeff a.2 i - coeff b.2 i| at hi
      rw [map_sub] at h
      rw [he,dist_eq_norm]
      simp only [p,add_sub_add_left_eq_sub]
      by_contra! hdist
      nlinarith only [hqJ,hi.trans h,mul_le_mul_of_nonneg_left hdist hJ.le]
    · have hd := hsep a.1 a.1.property b.1 b.1.property (fun e => he (Subtype.ext e))
      have h := (lipschitz_metricProjection Q).dist_le_mul (p a.1 a.2) (p b.1 b.2)
      rw [proj,proj,dist_eq_norm ((N:ℝ) • _) _,← smul_sub,norm_smul,
        Real.norm_eq_abs,abs_of_nonneg hN'.le] at h
      simp only [NNReal.coe_one,one_mul] at h
      rw [dist_eq_norm] at hd
      have hdist := (div_lt_iff₀ hN').mp hd
      have hqhalf : q+q ≤ 1 := by
        change 1/(4*J)+1/(4*J) ≤ 1
        field_simp
        linarith
      exact hqhalf.trans_lt (by linarith)
  have hh := card_mul_radius_pow_le (fun a : F × (Fin m → Fin N) => p a.1 a.2) hq
    (by positivity : 0 ≤ (N:ℝ)*(R+m*J)) (fun a => bound a.1 a.2) sep
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_mul,
    Nat.cast_pow] at hh
  have hscl : (N:ℝ)*(R+m*J)+q ≤ (N:ℝ)*H := by dsimp [H]; nlinarith
  have hpow := hh.trans (pow_le_pow_left₀ (by positivity) hscl n)
  rw [mul_pow,show (N:ℝ)^n = (N:ℝ)^m*(N:ℝ)^(n-m) by rw [← pow_add,Nat.add_sub_of_le hm]] at hpow
  have hh' : (F.card:ℝ)*q^n ≤ (N:ℝ)^(n-m)*H^n := by
    apply le_of_mul_le_mul_left _ (pow_pos hN' m)
    linarith only [hpow]
  calc (F.card:ℝ) ≤ ((N:ℝ)^(n-m)*H^n)/q^n := (le_div_iff₀ (pow_pos hq n)).mpr hh'
       _ = H^n/q^n*(N:ℝ)^(n-m) := by ring

theorem normalStratum_net_at_scale (K : Body n) (m j : ℕ) (hm : m ≤ n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ F : Finset (Space n),
      (F.card : ℝ)*t^(n-m) ≤ A ∧
      ∀ x ∈ normalStratum K m j, ∃ y ∈ F, dist x y ≤ 2*t := by
  obtain ⟨A,hA,net⟩ := normalStratum_net K m j hm
  refine ⟨A*2^(n-m),by positivity,?_⟩
  intro t ht ht₁
  let N := ⌈1/t⌉₊
  have hNt : 1 ≤ (N:ℝ)*t := (div_le_iff₀ ht).mp (Nat.le_ceil (1/t))
  have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hle : (N:ℝ)*t ≤ 2 := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/t)) ht
    change (N:ℝ)*t < (1/t+1)*t at h
    rw [add_mul,div_mul_cancel₀ _ ht.ne',one_mul] at h
    linarith
  obtain ⟨F,hF,hcover⟩ := net N hN
  refine ⟨F,?_,fun x hx => ?_⟩
  · calc (F.card:ℝ)*t^(n-m) ≤ (A*(N:ℝ)^(n-m))*t^(n-m) :=
           mul_le_mul_of_nonneg_right hF (pow_nonneg ht.le _)
         _ = A*((N:ℝ)*t)^(n-m) := by rw [mul_pow]; ring
         _ ≤ A*2^(n-m) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle _) hA
  · obtain ⟨y,hy,hxy⟩ := hcover x hx
    exact ⟨y,hy,hxy.trans ((div_le_iff₀ hN').mpr (by nlinarith))⟩

end AFEquality
