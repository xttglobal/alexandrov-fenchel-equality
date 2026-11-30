/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.Degenerate
import AFEquality.RadialApproximation

/-! The sufficient direction of Theorem 1 from the area integral and the ordinary AF inequality. -/

noncomputable section

namespace AFEquality

open MeasureTheory Set

variable {k : ℕ} {C : Fin k → Body (k+2)}

theorem area_reciprocity (μ : Body (k+2) → Measure (Sphere (k+2)))
    (area : ∀ P, IsMixedAreaMeasure (Fin.cons P C) (μ P)) (P Q : Body (k+2)) :
    ∫ u, sphereSupport P u ∂μ Q = ∫ u, sphereSupport Q u ∂μ P := by
  rw [(area Q).2, (area P).2]
  exact congrArg (fun z : ℝ => ((k+2 : ℕ) : ℝ)*z) (afVolume_comm P Q C)

/-- Agreement on the support with the ball suffices for equality of the mixed area measures.
Only the integral representation is required. -/
theorem area_eq_of_agree_on_ball_support (μ : Body (k+2) → Measure (Sphere (k+2)))
    (area : ∀ P, IsMixedAreaMeasure (Fin.cons P C) (μ P)) {P Q : Body (k+2)}
    (he : EqOn (sphereSupport P) (sphereSupport Q) (μ (ballBody _)).support) : μ P = μ Q := by
  let B := ballBody (k+2)
  have integrable (K T : Body (k+2)) : Integrable (sphereSupport K) (μ T) := by
    letI := (area T).1
    exact (sphereSupport K).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ball_mass (K : Body (k+2)) : (∫ u, sphereSupport B u ∂μ K) = (μ K).real univ := by
    have hb (u : Sphere (k+2)) : sphereSupport B u = 1 := h_unitBall u
    simp [hb]
  have lift (K H : Body (k+2)) (hKH : ∀ u, sphereSupport K u ≤ sphereSupport H u)
      (agree : EqOn (sphereSupport K) (sphereSupport H) (μ B).support) : μ K = μ H := by
    letI := (area K).1
    letI := (area H).1
    apply measure_eq_of_support_integral_le
    · rw [← ball_mass K, ← ball_mass H, area_reciprocity μ area B K, area_reciprocity μ area B H]
      exact integral_congr_ae (Filter.mem_of_superset Measure.support_mem_ae (fun _ hu => agree hu))
    · intro T
      rw [area_reciprocity μ area T K, area_reciprocity μ area T H]
      exact integral_mono (integrable K T) (integrable H T) hKH
  let H := hullPair P Q
  have hh (u : Sphere (k+2)) :
      sphereSupport H u = max (sphereSupport P u) (sphereSupport Q u) := h_hullPair P Q _
  have hP := lift P H (fun u => (le_max_left _ _).trans_eq (hh u).symm)
    (fun u hu => by rw [hh,he hu,max_self])
  have hQ := lift Q H (fun u => (le_max_right _ _).trans_eq (hh u).symm)
    (fun u hu => by rw [hh,he hu,max_self])
  exact hP.trans hQ.symm

/-- Every mixed area measure in the free slot is supported on the support with the ball.
A single point outside a large enough spherical cap can be separated using the convex hull
of the ball and a point on the radius. -/
theorem area_support_subset_ball (μ : Body (k+2) → Measure (Sphere (k+2)))
    (area : ∀ P, IsMixedAreaMeasure (Fin.cons P C) (μ P)) (T : Body (k+2)) :
    (μ T).support ⊆ (μ (ballBody _)).support := by
  let B := ballBody (k+2)
  intro u hu
  by_contra outside
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp (μ B).isOpen_compl_support u outside
  let R := 1+δ^2/2
  let H := hullPair B (pointBody (R • u.val))
  have unit (w : Sphere (k+2)) : ‖w.val‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
  have cap (w : Sphere (k+2)) :
      sphereSupport H w = max 1 (R*inner ℝ w.val u.val) := by
    change h (hullPair (ballBody _) _) _ = _
    rw [h_hullPair,h_unitBall,h_point,real_inner_smul_right]
  have agrees : EqOn (sphereSupport B) (sphereSupport H) (μ B).support := by
    intro w hw
    have hd : δ ≤ ‖w.val-u.val‖ := by
      apply le_of_not_gt
      exact fun hd => hball (show w ∈ Metric.ball u δ from hd) hw
    have hs := sq_le_sq' (by linarith [norm_nonneg (w.val-u.val)]) hd
    rw [norm_sub_sq_real,unit,unit] at hs
    have hdot : inner ℝ w.val u.val ≤ 1-δ^2/2 := by linarith
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hle := mul_le_mul_of_nonneg_left hdot hR
    rw [cap, max_eq_left]
    · exact h_unitBall w
    · dsimp only [R] at hle ⊢
      nlinarith only [hle,sq_nonneg (δ^2/2)]
  have same := area_eq_of_agree_on_ball_support μ area agrees
  have he : (∫ w, sphereSupport B w ∂μ T) = ∫ w, sphereSupport H w ∂μ T := by
    rw [area_reciprocity μ area B T,area_reciprocity μ area H T,same]
  letI := (area T).1
  have intg (P : Body (k+2)) : Integrable (sphereSupport P) (μ T) :=
    (sphereSupport P).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cmp (w : Sphere (k+2)) : sphereSupport B w ≤ sphereSupport H w := by
    rw [cap, show sphereSupport B w = 1 from h_unitBall w]
    exact le_max_left _ _
  have ae := (integral_eq_iff_of_ae_le (intg B) (intg H) (Filter.Eventually.of_forall cmp)).mp he
  have atU := Measure.support_subset_of_isClosed (isClosed_eq (sphereSupport B).continuous
    (sphereSupport H).continuous) ae hu
  change sphereSupport B u = sphereSupport H u at atU
  rw [cap,show sphereSupport B u = 1 from h_unitBall u,real_inner_self_eq_norm_sq,unit] at atU
  have hR : 1 < R := by dsimp [R]; linarith [sq_pos_of_pos hδ]
  simp only [one_pow,mul_one,max_eq_right hR.le] at atU
  exact hR.ne atU

/-- Translation, agreement on the ball support and finitely many degenerate pairs
imply AF equality. The two inputs are the defining measure formula and ordinary AF. -/
theorem equality_of_supported_decomposition (μ : Body (k+2) → Measure (Sphere (k+2)))
    (area : ∀ P, IsMixedAreaMeasure (Fin.cons P C) (μ P))
    (af : ∀ P Q, afVolume P P C * afVolume Q Q C ≤ afVolume P Q C ^ 2)
    {K L : Body (k+2)} (hd : EqualityOn C K L (μ (ballBody _)).support) : AFEqualityCase K L C := by
  obtain ⟨a,ha,v,m,M,N,deg,e⟩ := hd
  have measureEq := area_eq_of_agree_on_ball_support μ area e
  have matchPair (P Q : Body (k+2)) (he : μ P = μ Q) (T : Body (k+2)) :
      afVolume P T C = afVolume Q T C := by
    have h := (area P).2 T
    rw [he,(area Q).2] at h
    have hv : afVolume T Q C = afVolume T P C :=
      mul_left_cancel₀ (show ((k+2 : ℕ) : ℝ) ≠ 0 by positivity) h
    rw [afVolume_comm P T, afVolume_comm Q T, hv]
  have hzero (T : Body (k+2)) : afVolume 0 T C = 0 :=
    mixedVolume_point 0 0 (by simp [pointBody]; rfl)
  have add (P Q T) := afVolume_add_of_measure (area T) P Q
  have pairing (F : Fin m → Body (k+2)) (I : Finset (Fin m)) (T : Body (k+2)) :
      afVolume (∑ i ∈ I, F i) T C = ∑ i ∈ I, afVolume (F i) T C := by
    induction I using Finset.induction_on with
    | empty => simp [hzero]
    | insert j J hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, add, ih]
  have pairs (i : Fin m) (T) : afVolume (M i) T C = afVolume (N i) T C :=
    matchPair _ _ (degeneratePair_equal_measures μ area af (deg i)) T
  have prop (T) : afVolume K T C = a * afVolume L T C := by
    have hh := matchPair _ _ measureEq T
    rw [add, add, afVolume_translate, pairing, pairing] at hh
    simp_rw [pairs] at hh
    have hscale := afVolume_perturb (area T) 0 L ha.le
    simp only [zero_add, hzero] at hscale
    exact (add_right_cancel hh).trans hscale
  unfold AFEqualityCase
  rw [prop K, afVolume_comm L K]
  linear_combination (afVolume K L C) * (prop L)

end AFEquality
