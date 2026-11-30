/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.Auxiliary
import AFEquality.Translations
import Mathlib.Analysis.Normed.Affine.Convex

/-! Removing the origin-interior restriction on the test body in the polytopal area formula. -/

noncomputable section

namespace AFEquality

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Pointwise Topology

variable {n m : ℕ}

theorem exists_centered_polytope (n : ℕ) :
    ∃ Q : Body n, IsPolytope Q ∧ (0 : Space n) ∈ interior (Q : Set _) := by
  obtain ⟨b,hi,_⟩ := exists_mem_interior_convexHull_affineBasis
    (s := (univ : Set (Space n))) (x := (0 : Space n)) univ_mem
  let V := range b
  exact ⟨⟨convexHull ℝ V,convex_convexHull _ _,(finite_range b).isCompact_convexHull _,
    ⟨0,interior_subset hi⟩⟩,⟨V,finite_range b,rfl⟩,hi⟩

theorem isPolytope_pointBody (x : Space n) : IsPolytope (pointBody x) :=
  ⟨{x},finite_singleton _,(convexHull_singleton (𝕜 := ℝ) x).symm⟩

theorem mem_interior_body_add (K L : Body n) {x y : Space n} (hx : x ∈ K)
    (hy : y ∈ interior (L : Set _)) : x+y ∈ interior ((K+L : Body n) : Set _) :=
  subset_interior_add_right (Set.add_mem_add hx hy)

theorem smul_body_centered (Q : Body n) (hQ : (0 : Space n) ∈ interior (Q : Set _))
    {t : ℝ} (ht : 0 < t) : (0 : Space n) ∈ interior ((t • Q : Body n) : Set _) := by
  change (0 : Space n) ∈ interior (t • (Q : Set _))
  rw [interior_smul₀ ht.ne']
  simpa using (smul_mem_smul_set (a := t) hQ)

theorem mixedVolume_translate_first (P : Body (m+1)) (C : Fin m → Body (m+1)) (v : Space (m+1)) :
    mixedVolume (Fin.cons (P+pointBody v) C) = mixedVolume (Fin.cons P C) := by
  simp only [mixedVolume,List.ofFn_cons,differences_translate_slot]

/-- Centered full-dimensional polytopal tests force vanishing first moments. A polytope
with both zero and minus the translation vector in its interior gives two admissible tests. -/
theorem integral_point_eq_zero_of_centered_tests {C : Fin m → Body (m+1)}
    (μ : FiniteMeasure (Sphere (m+1))) (tests : ∀ P : Body (m+1), IsPolytope P →
      (0 : Space (m+1)) ∈ interior (P : Set _) → ∫ u, sphereSupport P u ∂μ =
        ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons P C)) (v : Space (m+1)) :
    ∫ u, sphereSupport (pointBody v) u ∂μ = 0 := by
  obtain ⟨Q,hQ,hQ₀⟩ := exists_centered_polytope (m+1)
  let V : Set (Space (m+1)) := {0,-v}
  have hvf : V.Finite := (finite_singleton _).insert _
  have hv0 : (0 : Space (m+1)) ∈ V := by simp [V]
  have hv1 : -v ∈ V := by simp [V]
  let H : Body (m+1) := ⟨convexHull ℝ V,convex_convexHull _ _,hvf.isCompact_convexHull _,
    ⟨0,subset_convexHull _ _ hv0⟩⟩
  have hh : IsPolytope H := ⟨V,hvf,rfl⟩
  let K := H+Q
  have hk₀ : (0 : Space (m+1)) ∈ interior (K : Set _) := by
    simpa only [K,add_zero] using mem_interior_body_add H Q (subset_convexHull ℝ V hv0) hQ₀
  have hkv : -v ∈ interior (K : Set _) := by
    simpa only [K,add_zero] using mem_interior_body_add H Q (subset_convexHull ℝ V hv1) hQ₀
  have hk' : (0 : Space (m+1)) ∈ interior ((K+pointBody v : Body (m+1)) : Set _) := by
    rw [add_comm K]
    simpa using mem_interior_body_add (pointBody v) K (x := v) rfl hkv
  have eq := (tests (K+pointBody v) ((hh.add hQ).add (isPolytope_pointBody _)) hk').trans
    ((congrArg (fun a : ℝ => ((m+1 : ℕ) : ℝ)*a) (mixedVolume_translate_first K C v)).trans
      (tests K (hh.add hQ) hk₀).symm)
  have integ (P : Body (m+1)) : Integrable (sphereSupport P) (μ : Measure _) :=
    (sphereSupport P).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have add (u : Sphere _) : sphereSupport (K+pointBody v) u =
      sphereSupport K u + sphereSupport (pointBody v) u := h_add ..
  simp_rw [add] at eq
  rw [integral_add (integ _) (integ _)] at eq
  linarith

/-- Testing centered full-dimensional polytopes suffices for the integral against every compact
convex test body. Flat tests follow by adding a shrinking simplex and taking the Hausdorff limit. -/
theorem isMixedAreaMeasure_of_centered_tests {C : Fin m → Body (m+1)}
    (μ : FiniteMeasure (Sphere (m+1))) (tests : ∀ P : Body (m+1), IsPolytope P →
      (0 : Space (m+1)) ∈ interior (P : Set _) → ∫ u, sphereSupport P u ∂μ =
        ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons P C)) : IsMixedAreaMeasure C μ := by
  obtain ⟨Q,hQ,hQ₀⟩ := exists_centered_polytope (m+1)
  let S := {P : Body (m+1) | ∫ u, sphereSupport P u ∂μ = ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons P C)}
  have closed : IsClosed S := isClosed_eq
    ((continuous_sphere_integral (μ : Measure (Sphere (m+1)))).comp (lipschitz_sphereSupport (m+1)).continuous)
    (continuous_areaValue_body C)
  apply isMixedAreaMeasure_of_polytope_tests μ
  intro P hP
  obtain ⟨x,hx⟩ := P.nonempty
  have full (B : Body (m+1)) (hB : IsPolytope B) (hi : x ∈ interior (B : Set _)) : B ∈ S := by
    have hc : (0 : Space (m+1)) ∈ interior ((B + pointBody (-x) : Body (m+1)) : Set _) := by
      rw [add_comm B]
      simpa using mem_interior_body_add (pointBody (-x)) B (x := -x) rfl hi
    have he := tests _ (hB.add (isPolytope_pointBody _)) hc
    have add (u : Sphere _) : sphereSupport (B+pointBody (-x)) u =
        sphereSupport B u + sphereSupport (pointBody (-x)) u := h_add ..
    have integ (K : Body (m+1)) : Integrable (sphereSupport K) (μ : Measure _) :=
      (sphereSupport K).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp_rw [add] at he
    rwa [integral_add (integ _) (integ _),integral_point_eq_zero_of_centered_tests μ tests,add_zero,
      mixedVolume_translate_first] at he
  have lim : Tendsto (fun t : ℝ => P+t • Q) (𝓝[>] 0) (𝓝 P) := by
    have h : Tendsto (fun t : ℝ => P+t • Q) (𝓝 0) (𝓝 (P+0)) :=
      ((continuous_body_add _).tendsto (P,0)).comp
        (tendsto_const_nhds.prodMk_nhds (tendsto_smul_body_zero Q))
    simpa using h.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  apply closed.mem_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  apply full _ (hP.add (hQ.smul t))
  simpa only [add_zero] using mem_interior_body_add P (t • Q) hx (smul_body_centered Q hQ₀ ht)

theorem volumeDifferences_translate_references (k : ℕ) (C : Fin k → Body n) (v : Fin k → Space n) :
    volumeDifferences (List.ofFn (fun i => C i+pointBody (v i))) = volumeDifferences (List.ofFn C) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.ofFn_succ (f := C),differences_translate_slot]
    exact congrArg (fwdDiff (C 0)) (ih (C ∘ Fin.succ) (v ∘ Fin.succ))

theorem mixedVolume_translate_references (K : Body (m+1)) (C : Fin m → Body (m+1))
    (v : Fin m → Space (m+1)) :
    mixedVolume (Fin.cons K (fun i => C i + pointBody (v i))) = mixedVolume (Fin.cons K C) := by
  simp only [mixedVolume,List.ofFn_cons]
  exact congrArg (fun f : Body (m+1) → ℝ => fwdDiff K f 0 / ((m+1).factorial : ℝ))
    (volumeDifferences_translate_references _ C v)

theorem dense_full_polytopes (n : ℕ) :
    Dense {P : Body n | IsPolytope P ∧ (interior (P : Set (Space n))).Nonempty} := by
  obtain ⟨Q,hQ,hQ₀⟩ := exists_centered_polytope n
  intro K
  apply closure_minimal _ isClosed_closure ((dense_polytopes n) K)
  intro P hP
  obtain ⟨x,hx⟩ := P.nonempty
  have lim : Tendsto (fun t : ℝ => P+t • Q) (𝓝[>] 0) (𝓝 P) := by
    have h : Tendsto (fun t : ℝ => P+t • Q) (𝓝 0) (𝓝 (P+0)) :=
      ((continuous_body_add _).tendsto (P,0)).comp
        (tendsto_const_nhds.prodMk_nhds (tendsto_smul_body_zero Q))
    simpa using h.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  apply mem_closure_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  refine ⟨IsPolytope.add hP (hQ.smul t),x,?_⟩
  simpa only [add_zero] using mem_interior_body_add P (t • Q) hx (smul_body_centered Q hQ₀ ht)

/-- To construct the general mixed area measures, both the reference tuples and the tests
may be restricted to polytopes containing the origin in their interiors. -/
theorem existsUnique_area_of_centered_polytope_formula
    (hp : ∀ D : Fin m → Body (m+1), (∀ i, IsPolytope (D i)) →
      (∀ i, (0 : Space (m+1)) ∈ interior (D i : Set _)) →
      ∃ μ : FiniteMeasure (Sphere (m+1)), ∀ P : Body (m+1), IsPolytope P →
        (0 : Space (m+1)) ∈ interior (P : Set _) →
        ∫ u, sphereSupport P u ∂μ = ((m+1 : ℕ) : ℝ) * mixedVolume (Fin.cons P D))
    (C : Fin m → Body (m+1)) : ∃! μ : Measure (Sphere (m+1)), IsMixedAreaMeasure C μ := by
  let P : Set (Fin m → Body (m+1)) := univ.pi fun _ : Fin m =>
    {K : Body (m+1) | IsPolytope K ∧ (interior (K : Set (Space (m+1)))).Nonempty}
  apply existsUnique_area_of_dense_references P (dense_pi _ (fun _ _ => dense_full_polytopes _)) _ C
  intro D hD
  choose x hx using fun i => (hD i trivial).2
  let F (i : Fin m) := D i + pointBody (-x i)
  have pf (i) : IsPolytope (F i) := (IsPolytope.add (hD i trivial).1 (isPolytope_pointBody _))
  have center (i) : (0 : Space (m+1)) ∈ interior (F i : Set _) := by
    dsimp only [F]
    rw [add_comm (D i) (pointBody (-x i))]
    simpa using mem_interior_body_add (pointBody (-x i)) (D i) (x := -x i) rfl (hx i)
  obtain ⟨μ,hm⟩ := hp F pf center
  have rep := isMixedAreaMeasure_of_centered_tests μ hm
  exact ⟨μ,rep.1,fun K => (rep.2 K).trans (congrArg (fun a : ℝ => ((m+1 : ℕ) : ℝ)*a)
    (mixedVolume_translate_references K D (fun i => -x i)))⟩

end AFEquality
