/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NormalPacking
import AFEquality.DiagonalAreaBound
import AFEquality.UpperSupport

/-! Upper support inclusion for arbitrary convex bodies via the compact
strata of the normal map and an exterior tube bound. -/
noncomputable section
namespace AFEquality
open Set MeasureTheory
open scoped NNReal Pointwise
variable {m : ℕ}

private theorem diagonal_tube_from_patch_net (K L : Body (m+2)) (P : Set (Space (m+2)))
    (k e : ℕ) (deg : k+e+1 = m+2)
    (net : ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ F : Finset (Space (m+2)),
      (F.card:ℝ)*t^k ≤ A ∧ ∀ x ∈ P, ∃ y ∈ F, dist x y ≤ 2*t) :
    ∃ M : ℝ, ∀ t : ℝ≥0, 0 < t → t ≤ 1 →
      (mixedAreaMeasure (fun _ => K+t • L) : Measure _).real (facePatch K P) ≤ M*(t:ℝ)^e := by
  classical
  obtain ⟨A,hA,net⟩ := net
  obtain ⟨R,hR,hl⟩ := L.isCompact.isBounded.exists_pos_norm_le
  let ρ := R+3
  let V := volume.real (Metric.closedBall (0 : Space (m+2)) 1)
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨A*(3*ρ)^(m+2)*V/ρ,?_⟩
  intro t ht ht₁
  have ht' : 0 < (t:ℝ) := ht
  obtain ⟨F,hF,hcov⟩ := net t ht' ht₁
  let c (i : Fin (Fintype.card F)) : Space (m+2) := ((Fintype.equivFin F).symm i).val
  let Y := K+t • L
  have sub : facePatch K P ⊆ facePatch Y (⋃ i, Metric.ball (c i) (ρ*t)) := by
    intro u hu z hz
    change z ∈ exposedFace (K+(t:ℝ) • L) u.val at hz
    rw [exposedFace_add,exposedFace_smul_body L _ ht'] at hz
    obtain ⟨x,hx,_,⟨l,hL,rfl⟩,rfl⟩ := hz
    obtain ⟨y,hy,hd⟩ := hcov x (hu hx)
    refine mem_iUnion.mpr ⟨(Fintype.equivFin F) ⟨y,hy⟩,?_⟩
    have he : c ((Fintype.equivFin F) ⟨y,hy⟩) = y := by simp [c]
    rw [he,Metric.mem_ball]
    have h := dist_triangle (x+(t:ℝ) • l) x y
    rw [dist_eq_norm (x+_) x,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht'.le] at h
    have hlt := mul_le_mul_of_nonneg_left (hl l hL.1) ht'.le
    dsimp [ρ]
    nlinarith
  have h := (measureReal_mono (μ := (mixedAreaMeasure (fun _ : Fin (m+1) => Y) : Measure _)) sub).trans
    (diagonal_area_facePatch_ball_cover Y c (mul_pos hρ ht'))
  simp only [Fintype.card_coe] at h
  apply h.trans
  change (F.card:ℝ) * ((3*(ρ*(t:ℝ)))^(m+2) * V) / (ρ*(t:ℝ)) ≤
    (A*(3*ρ)^(m+2)*V/ρ)*(t:ℝ)^e
  have hs : (t:ℝ)^(m+2) = (t:ℝ)^k*(t:ℝ)^e*(t:ℝ) := by rw [← deg,pow_succ,pow_add]
  calc
    _ = ((F.card:ℝ)*(t:ℝ)^k) * (((3*ρ)^(m+2)*V/ρ)*(t:ℝ)^e) := by
      rw [← mul_assoc (3:ℝ) ρ (t:ℝ),mul_pow,hs]
      field_simp [hρ.ne',ht'.ne']
    _ ≤ A*(((3*ρ)^(m+2)*V/ρ)*(t:ℝ)^e) :=
      mul_le_mul_of_nonneg_right hF (by positivity)
    _ = _ := by ring

/-- The mixed tube bound. A single Borel exceptional set for K works for
every number of K slots greater than k. -/
theorem mixedArea_large_normal_cone_null (K L : Body (m+2)) (k : ℕ) (hk : k ≤ m) :
    ∃ A : Set (Sphere (m+2)), MeasurableSet A ∧
      {u | m+2-k ≤ Module.finrank ℝ (Submodule.span ℝ (faceNormalCone K u.val))} ⊆ A ∧
      ∀ I : Finset (Fin (m+1)), k < I.card →
        (mixedAreaMeasure (I.piecewise (fun _ => K) (fun _ => L)) : Measure _) A = 0 := by
  classical
  let r := m+2-k
  let S := fun j => normalStratum K r j
  let A := ⋃ j : ℕ, facePatch K (S j)
  have hkr : m+2-r = k := Nat.sub_sub_self (by omega)
  refine ⟨A,MeasurableSet.iUnion (fun j =>
    (isGδ_facePatch K (isCompact_normalStratum K r j).isClosed).measurableSet),?_,?_⟩
  · intro u hu
    obtain ⟨j,hj⟩ := exposedFace_subset_normalStratum K u.val r hu
    exact mem_iUnion.mpr ⟨j,hj⟩
  intro I hi
  let D := I.piecewise (fun _ => K) (fun _ => L)
  let E (t : ℝ≥0) : FiniteMeasure (Sphere (m+2)) :=
    mixedAreaMeasure (fun _ : Fin (m+1) => K+t • (L+ballBody _))
  let T := fun (t : ℝ≥0) (i : Fin (m+1)) => if i ∈ I then 1 else t
  have hf : Finset.univ.filter (fun i => i ∉ I) = Iᶜ := by ext i; simp
  have lower (t : ℝ≥0) : t^Iᶜ.card • (mixedAreaMeasure D : Measure (Sphere (m+2))) ≤
      (E t : Measure (Sphere (m+2))) := by
    rw [show t^Iᶜ.card = ∏ i, T t i by simp [T,Finset.prod_ite,hf]]
    apply mixedArea_summand_domination
      (fun C : Fin (m+1) → Body (m+2) => (mixedAreaMeasure C : Measure _))
      mixedAreaMeasure_represents D (fun _ => K+t • (L+ballBody _)) (T t)
    intro i
    by_cases h : i ∈ I
    · exact ⟨t • (L+ballBody _),by simp [D,T,h,Finset.piecewise]⟩
    · exact ⟨K+t • ballBody _,by simp [D,T,h,Finset.piecewise,smul_add]; abel⟩
  apply measure_iUnion_null_iff.mpr
  intro j
  obtain ⟨M,hM⟩ := diagonal_tube_from_patch_net K (L+ballBody _) (S j) k (m+1-k)
    (by omega) (by simpa only [S,hkr] using normalStratum_net_at_scale K r j (Nat.sub_le _ _))
  apply measure_null_of_power_comparison (mixedAreaMeasure D : Measure _) E (facePatch K (S j))
    Iᶜ.card lower (M := |M|)
  intro t ht ht₁
  have he : Iᶜ.card+1 ≤ m+1-k := by
    rw [Finset.card_compl,Fintype.card_fin]
    have hh := I.card_le_univ
    simp only [Fintype.card_fin] at hh
    omega
  exact (hM t ht ht₁).trans ((mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one t.coe_nonneg ht₁ he) (abs_nonneg M)))

/-- The support of the mixed area measure is contained in the closure of
the exposed directions and, consequently, in that of the extreme directions. -/
theorem upper_support_bodies (C : Fin (m+1) → Body (m+2)) :
    (mixedAreaMeasure C : Measure _).support ⊆ closure (exposedDirections C) ∧
      closure (exposedDirections C) ⊆ closure (extremeDirections C) := by
  classical
  let k := fun I : Finset (Fin (m+1)) => I.card-1
  let r := fun I : Finset (Fin (m+1)) => (m+2)-k I
  let P := fun I j => normalStratum (groupSum C I) (r I) j
  have hk (I : Finset (Fin (m+1))) : k I ≤ m+2 := by
    have hi := I.card_le_univ
    simp only [Fintype.card_fin] at hi
    dsimp [k]
    omega
  apply (upper_support_from_face_patches
    (fun D : Fin (m+1) → Body (m+2) => (mixedAreaMeasure D : Measure _))
    mixedAreaMeasure_represents C P (fun I j => (isCompact_normalStratum _ _ _).isClosed) ?_ ?_).2
  · intro I u hi hbad
    let W := Submodule.span ℝ (faceNormalCone (groupSum C I) u.val)
    have hh := W.finrank_add_finrank_orthogonal
    simp only [finrank_euclideanSpace,Fintype.card_fin] at hh
    change Module.finrank ℝ Wᗮ < I.card at hbad
    have hr : r I ≤ Module.finrank ℝ W := by dsimp [r,k]; omega
    exact exposedFace_subset_normalStratum _ _ _ hr
  · intro I j hi
    have hcard := Finset.card_pos.mpr hi
    have hI := I.card_le_univ
    simp only [Fintype.card_fin] at hI
    apply diagonal_tube_from_patch_net _ _ _ (k I) (Iᶜ.card+1)
    · dsimp [k]
      rw [Finset.card_compl,Fintype.card_fin]
      omega
    · simpa only [P,r,Nat.sub_sub_self (hk I)] using
        normalStratum_net_at_scale (groupSum C I) (r I) j (Nat.sub_le _ _)

end AFEquality
