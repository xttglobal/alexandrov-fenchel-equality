/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PolytopalDifferences
import AFEquality.CenteredTests
import AFEquality.FixedPencil
import AFEquality.LineMeasure

noncomputable section
open Set MeasureTheory
open scoped Pointwise NNReal
namespace AFEquality

private theorem sum_isPolytope {ι : Type*} {n : ℕ} (I : Finset ι) (C : ι → Body n)
    (hc : ∀ i, IsPolytope (C i)) : IsPolytope (∑ i ∈ I, C i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isPolytope_pointBody (0 : Space n)
  | insert i I hi ih => rw [Finset.sum_insert hi]; exact (hc i).add ih

private theorem zero_mem_sum {ι : Type*} {n : ℕ} (I : Finset ι) (C : ι → Body n)
    (hc : ∀ i, (0 : Space n) ∈ C i) : (0 : Space n) ∈ ∑ i ∈ I, C i := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact rfl
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact ⟨0,hc i,0,ih,zero_add 0⟩

private theorem centered_add_right {n : ℕ} (K L : Body n) (hK : (0 : Space n) ∈ K)
    (hL : (0 : Space n) ∈ interior (L : Set _)) :
    (0 : Space n) ∈ interior ((K+L : Body n) : Set _) := by
  simpa using mem_interior_body_add K L hK hL

private theorem succ_smul_body {n : ℕ} (P : Body n) {t : ℝ} (ht : 0 ≤ t) :
    (t+1) • P = t • P + P := by
  let a : ℝ≥0 := ⟨t, ht⟩
  change (a+1) • P = a • P + P
  exact (add_smul a (1 : ℝ≥0) P).trans (congrArg (fun X => a • P + X) (one_smul ℝ≥0 P))

/-- In one common normal fan, polarizing the shell formula produces the mixed
face weights of the reference tuple. The reference induction hypothesis is
area-measure existence in the immediately lower dimension. -/
private theorem polarized_pencil {m : ℕ}
    (lower : ∀ D : Fin m → Body (m+1), ∃ μ : Measure (Sphere (m+1)), IsMixedAreaMeasure D μ)
    (Q P : Body (m+2)) (C : Fin (m+1) → Body (m+2))
    (hq : IsPolytope Q) (hp : IsPolytope P) (hc : ∀ i, IsPolytope (C i))
    (q₀ : (0 : Space (m+2)) ∈ interior (Q : Set _))
    (p₀ : (0 : Space (m+2)) ∈ interior (P : Set _))
    (c₀ : ∀ i, (0 : Space (m+2)) ∈ C i) :
    let M := (Q+P) + ∑ i, C i
    let hm := (hq.add hp).add (sum_isPolytope Finset.univ C hc)
    ((m+2).factorial : ℝ) * mixedVolume (Fin.cons P C) =
      ((m+1).factorial : ℝ) * ∑ u ∈ polytopeNormals M hm,
        h P u.val * mixedVolume (fun j => projectedFace (C j) u) := by
  classical
  dsimp only
  let M := (Q+P) + ∑ i, C i
  have hm : IsPolytope M := (hq.add hp).add (sum_isPolytope Finset.univ C hc)
  let U := polytopeNormals M hm
  have rQP : faceRefines M (Q+P) := faceRefines.left (Q+P) (∑ i, C i)
  have rQ := rQP.trans (faceRefines.left Q P)
  have rP := rQP.trans (faceRefines.right Q P)
  have rC (i) : faceRefines M (C i) :=
    (faceRefines.right (Q+P) _).trans (faceRefines.summand Finset.univ C (Finset.mem_univ i))
  let D := {K : Body (m+2) | IsPolytope K ∧ (0 : Space (m+2)) ∈ interior (K : Set _) ∧ faceRefines M K}
  apply remove_auxiliary_base (Q+P) P C
  intro t ht
  have hts : t ≤ t+1 := by linarith
  let π (u : U) (K : Body (m+2)) := projectedFace K u.val
  have K₀ : t • Q ∈ D := ⟨hq.smul t, smul_body_centered _ q₀ ht, rQ.smul ht.le⟩
  have step : ∀ B ∈ D, ∀ A ∈ List.ofFn C, B+A ∈ D := by
    rintro B ⟨bpoly,bc,br⟩ A ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    have cen := centered_add_right _ _ (c₀ i) bc
    rw [add_comm (C i) B] at cen
    exact ⟨bpoly.add (hc i), cen, br.add (rC i)⟩
  have eq := (volumeDifferences_shell P t (t+1) D (fun u : U => h P u.val.val) π
    (fun u K A => projectedFace_add K A u.val)
    (fun B _ u => intervalIntegrable_projectedFace_pencil B P u.val ht hts)
    (fun B hB => facet_pencil_volume_increment_fixedNormals_subtype hm hB.1 hp hB.2.1 p₀
      hB.2.2 rP ht hts) (List.ofFn C) step (t • Q) K₀).2
  have value (u : U) :
      (∫ r in t..t+1, volumeDifferences ((List.ofFn C).map (π u)) (π u (t • Q+r • P))) =
        ((m+1).factorial : ℝ) * mixedVolume (fun j => projectedFace (C j) u.val) := by
    obtain ⟨μ,area⟩ := lower (π u ∘ Fin.tail C)
    have H := integrated_projected_differences (C 0) (Fin.tail C) (π u) area
      (fun r => π u (t • Q+r • P)) t (t+1)
    rw [show t+1-t=1 by ring,one_mul] at H
    have ev : Fin.cons (π u (C 0)) (π u ∘ Fin.tail C) =
        (fun j => projectedFace (C j) u.val) :=
      Fin.cons_self_tail (fun j => projectedFace (C j) u.val)
    rw [ev] at H
    rw [List.ofFn_succ (f := C)]
    exact H
  simp_rw [value] at eq
  rw [succ_smul_body P ht.le, ← add_assoc (t • Q) (t • P) P, ← smul_add t Q P] at eq
  rw [eq, Finset.mul_sum]
  rw [Finset.sum_coe_sort U (fun u => h P u.val *
    (((m+1).factorial : ℝ) * mixedVolume (fun j => projectedFace (C j) u)))]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem sum_eq_of_common_support {ι : Type*} [DecidableEq ι] (S T : Finset ι)
    (f : ι → ℝ) (hs : ∀ i, f i ≠ 0 → i ∈ S) (ht : ∀ i, f i ≠ 0 → i ∈ T) :
    ∑ i ∈ S, f i = ∑ i ∈ T, f i := by
  calc _ = ∑ i ∈ S ∩ T, f i := (Finset.sum_subset Finset.inter_subset_left (by
         intro i his hn
         by_contra h
         exact hn (Finset.mem_inter.mpr ⟨his,ht i h⟩))).symm
       _ = _ := Finset.sum_subset Finset.inter_subset_right (by
         intro i hit hn
         by_contra h
         exact hn (Finset.mem_inter.mpr ⟨hs i h,hit⟩))

/-- A single finite normal set determined before the test works in the upper
dimension. Its weights are nonnegative mixed volumes of projected faces. -/
theorem centered_polytopal_facet_formula {m : ℕ}
    (lower : ∀ D : Fin m → Body (m+1), ∃ μ : Measure (Sphere (m+1)), IsMixedAreaMeasure D μ)
    (C : Fin (m+1) → Body (m+2)) (hc : ∀ i, IsPolytope (C i))
    (c₀ : ∀ i, (0 : Space (m+2)) ∈ C i) :
    ∃ S : Finset (Sphere (m+2)),
      (∀ u, 0 ≤ mixedVolume (fun i => projectedFace (C i) u)) ∧
      (∀ u, mixedVolume (fun i => projectedFace (C i) u) ≠ 0 → u ∈ S) ∧
      ∀ P : Body (m+2), IsPolytope P → (0 : Space (m+2)) ∈ interior (P : Set _) →
        ∑ u ∈ S, h P u.val * mixedVolume (fun i => projectedFace (C i) u) =
          ((m+2 : ℕ) : ℝ) * mixedVolume (Fin.cons P C) := by
  classical
  obtain ⟨Q,hq,q₀⟩ := exists_centered_polytope (m+2)
  let sumC := ∑ i, C i
  have hC : IsPolytope sumC := sum_isPolytope Finset.univ C hc
  have hC₀ : (0 : Space (m+2)) ∈ sumC := zero_mem_sum Finset.univ C c₀
  let S := polytopeNormals (Q+sumC) (hq.add hC)
  let W (u : Sphere (m+2)) := mixedVolume (fun i => projectedFace (C i) u)
  have supp (B : Body (m+2)) (hB : IsPolytope B) (b₀ : (0 : Space (m+2)) ∈ interior (B : Set _))
      (u : Sphere (m+2)) (hw : W u ≠ 0) : u ∈ polytopeNormals (B+sumC) (hB.add hC) := by
    apply mixed_face_weight_supported B C (hB.add hC) _ u hw
    simpa only [add_comm sumC B] using centered_add_right sumC B hC₀ b₀
  refine ⟨S, fun u => ?_, supp Q hq q₀, fun P hp p₀ => ?_⟩
  · let E (i : Fin (m+1)) := projectedFace (C i) u
    obtain ⟨μ,area⟩ := lower (Fin.tail E)
    have hh := mixedVolume_nonneg_of_area area (E 0)
    rw [Fin.cons_self_tail E] at hh
    exact hh
  · have hb := polarized_pencil lower Q P C hq hp hc q₀ p₀ c₀
    let T := polytopeNormals ((Q+P)+sumC) ((hq.add hp).add hC)
    let f (u : Sphere (m+2)) := h P u.val * W u
    have he : ∑ u ∈ S, f u = ∑ u ∈ T, f u :=
      sum_eq_of_common_support S T f
        (fun u hu => supp Q hq q₀ u (right_ne_zero_of_mul hu))
        (fun u hu => supp (Q+P) (hq.add hp) (centered_add_right _ _ (interior_subset q₀) p₀)
          u (right_ne_zero_of_mul hu))
    change ∑ u ∈ S, f u = _
    change ((m+2).factorial : ℝ) * _ = ((m+1).factorial : ℝ) * ∑ u ∈ T, f u at hb
    rw [he]
    have fac : ((m+1).factorial : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ fac
    rw [← hb, Nat.factorial_succ, Nat.cast_mul]
    ring

/-- Existence and uniqueness for every tuple of nonempty compact convex bodies,
including flat bodies. The construction uses the one-dimensional endpoint
measure and induction on projected faces of polytopes, then Hausdorff approximation. -/
theorem existsUnique_mixedAreaMeasure (m : ℕ) (C : Fin m → Body (m+1)) :
    ∃! μ : Measure (Sphere (m+1)), IsMixedAreaMeasure C μ := by
  induction m with
  | zero =>
    have h := lineAreaMeasure_represents C
    exact ⟨lineAreaMeasure,h,fun _ hν => hν.unique h⟩
  | succ m ih =>
    apply existsUnique_area_of_centered_polytope_formula _ C
    intro D hd d₀
    obtain ⟨S,hn,_,formula⟩ := centered_polytopal_facet_formula
      (fun E => (ih E).exists) D hd (fun i => interior_subset (d₀ i))
    obtain ⟨μ,hμ⟩ := finiteMeasure_of_face_weights S
      (fun u => mixedVolume (fun j => projectedFace (D j) u)) (fun u _ => hn u)
    exact ⟨μ,fun P hp p₀ => (hμ P).trans (formula P hp p₀)⟩

/-- The mixed area measure of a tuple of compact convex bodies in Euclidean space. -/
def mixedAreaMeasure {m : ℕ} (C : Fin m → Body (m+1)) : FiniteMeasure (Sphere (m+1)) :=
  let H := (existsUnique_mixedAreaMeasure m C).exists
  ⟨H.choose, H.choose_spec.1⟩

theorem mixedAreaMeasure_represents {m : ℕ} (C : Fin m → Body (m+1)) :
    IsMixedAreaMeasure C (mixedAreaMeasure C) :=
  (existsUnique_mixedAreaMeasure m C).exists.choose_spec

end AFEquality
