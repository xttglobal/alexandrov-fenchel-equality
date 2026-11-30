/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FacetInduction
import AFEquality.CriticalCollections
import AFEquality.LinearImages
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Finset.Piecewise

noncomputable section
open Set MeasureTheory
open scoped Pointwise
namespace AFEquality

private def stretch {n : ℕ} (S : Submodule ℝ (Space n)) : Space n →ₗ[ℝ] Space n :=
  let e := S.prodEquivOfIsCompl Sᗮ S.isCompl_orthogonal
  e.toLinearMap ∘ₗ
    LinearMap.prodMap ((2 : ℝ) • (LinearMap.id : S →ₗ[ℝ] S)) (LinearMap.id : Sᗮ →ₗ[ℝ] Sᗮ) ∘ₗ
    e.symm.toLinearMap

private theorem stretch_det {n : ℕ} (S : Submodule ℝ (Space n)) :
    LinearMap.det (stretch S) = (2 : ℝ) ^ Module.finrank ℝ S := by
  let e := S.prodEquivOfIsCompl Sᗮ S.isCompl_orthogonal
  let T := LinearMap.prodMap ((2 : ℝ) • (LinearMap.id : S →ₗ[ℝ] S))
    (LinearMap.id : Sᗮ →ₗ[ℝ] Sᗮ)
  exact (LinearMap.det_conj T e).trans (by
    simp only [T, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, mul_one])

private theorem stretch_pair {n : ℕ} (S : Submodule ℝ (Space n)) (p : S × Sᗮ) :
    stretch S (S.prodEquivOfIsCompl Sᗮ S.isCompl_orthogonal p) =
      S.prodEquivOfIsCompl Sᗮ S.isCompl_orthogonal ((2 : ℝ) • p.1, p.2) := by
  let e := S.prodEquivOfIsCompl Sᗮ S.isCompl_orthogonal
  change e (((2 : ℝ) • (e.symm (e p)).1), (e.symm (e p)).2) = _
  rw [e.symm_apply_apply]

private theorem stretch_on {n : ℕ} (S : Submodule ℝ (Space n)) {x : Space n} (hx : x ∈ S) :
    stretch S x = (2 : ℝ) • x := by
  simpa using stretch_pair S (⟨x,hx⟩,0)

private theorem ball_subset_stretch {n : ℕ} (S : Submodule ℝ (Space n)) (R : ℝ) :
    Metric.closedBall 0 R ⊆ stretch S '' Metric.closedBall 0 R := by
  intro x hx
  let e := S.prodEquivOfIsCompl Sᗮ S.isCompl_orthogonal
  let p := e.symm x
  let q : S × Sᗮ := ((1/2 : ℝ) • p.1,p.2)
  have hp : e p = x := e.apply_symm_apply x
  have cover : stretch S (e q) = x := by
    rw [stretch_pair]
    simpa [q, e, smul_smul] using hp
  refine ⟨e q, ?_, cover⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  apply le_trans _ hx
  rw [← hp, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have norm_pair (w : S × Sᗮ) : ‖e w‖^2 = ‖(w.1 : Space n)‖^2 + ‖(w.2 : Space n)‖^2 := by
    simpa only [e, Submodule.coe_prodEquivOfIsCompl', sq] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
        (Submodule.inner_right_of_mem_orthogonal w.1.property w.2.property)
  rw [norm_pair, norm_pair]
  change ‖(1/2 : ℝ) • (p.1 : Space n)‖^2 + _ ≤ _
  rw [norm_smul]
  norm_num <;> nlinarith [sq_nonneg ‖(p.1 : Space n)‖]

private theorem mixedVolume_mono_update {m : ℕ} (D : Fin (m+1) → Body (m+1))
    (i : Fin (m+1)) {P : Body (m+1)}
    (hP : (D i : Set (Space (m+1))) ⊆ (P : Set (Space (m+1)))) :
    mixedVolume D ≤ mixedVolume (Function.update D i P) := by
  have h := (existsUnique_mixedAreaMeasure m (Fin.tail (D ∘ Equiv.swap 0 i))).exists.choose_spec
  have h' := mixedVolume_mono_of_area h hP
  rw [← mixedVolume_update_first D i (D i), Function.update_eq_self, ← mixedVolume_update_first D i P] at h'
  exact h'

/-- Inclusion in every input slot increases mixed volume, also for flat inputs. -/
theorem mixedVolume_monotone {m : ℕ} (D E : Fin (m+1) → Body (m+1))
    (h : ∀ i, (D i : Set (Space (m+1))) ⊆ (E i : Set (Space (m+1)))) :
    mixedVolume D ≤ mixedVolume E := by
  classical
  have step (s : Finset (Fin (m+1))) : mixedVolume D ≤ mixedVolume (s.piecewise E D) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.piecewise_insert]
      exact ih.trans (mixedVolume_mono_update _ _ (by simpa [hi] using h i))
  simpa only [Finset.piecewise_univ] using step Finset.univ

private theorem mixedVolume_double_update {m : ℕ} (D : Fin (m+1) → Body (m+1)) (i : Fin (m+1)) :
    mixedVolume (Function.update D i (D i+D i)) = 2 * mixedVolume D := by
  let C := Fin.tail (D ∘ Equiv.swap 0 i)
  obtain ⟨μ,hμ⟩ := (existsUnique_mixedAreaMeasure m C).exists
  have H := volumeDifferences_at_base (D i) (D i) C
  rw [volumeDifferences_base_of_area hμ] at H
  have hf : ((m+1).factorial : ℝ) ≠ 0 := by positivity
  have eq := mul_left_cancel₀ hf H
  have first := mixedVolume_update_first D i (D i)
  rw [Function.update_eq_self] at first
  rw [mixedVolume_update_first, first]
  change mixedVolume (Fin.cons (D i+D i) C) = 2 * mixedVolume (Fin.cons (D i) C)
  linarith only [eq]

private theorem mixedVolume_double_subset {m : ℕ} (D : Fin (m+1) → Body (m+1))
    (s : Finset (Fin (m+1))) :
    mixedVolume (s.piecewise (fun i => D i+D i) D) = (2 : ℝ)^s.card * mixedVolume D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    let E := s.piecewise (fun k => D k+D k) D
    have he : E i = D i := Finset.piecewise_eq_of_notMem _ _ _ hi
    have h := mixedVolume_double_update E i
    rw [he] at h
    rw [Finset.piecewise_insert, h, Finset.card_insert_of_notMem hi, pow_succ]
    change 2 * mixedVolume (s.piecewise (fun k => D k+D k) D) = _
    rw [ih]
    ring

private theorem double_eq_real_smul {n : ℕ} (K : Body n) : K+K = (2 : ℝ) • K := by
  change K+K = (2 : NNReal) • K
  calc K+K = (1 : NNReal) • K + (1 : NNReal) • K := by rw [one_smul]
       _ = ((1 : NNReal) + 1) • K := (add_smul (1 : NNReal) 1 K).symm
       _ = (2 : NNReal) • K := congrArg (fun a : NNReal => a • K) (by norm_num)

/-- More bodies in a common subspace than its dimension force mixed volume to
vanish. Dilating the subspace doubles each constrained body, expands all other
enclosing balls, and multiplies ambient volume by only two to the subspace dimension. -/
theorem mixedVolume_eq_zero_of_deficient_subfamily {m : ℕ} (D : Fin (m+1) → Body (m+1))
    (s : Finset (Fin (m+1))) (S : Submodule ℝ (Space (m+1)))
    (hs : Module.finrank ℝ S < s.card)
    (hD : ∀ i ∈ s, (D i : Set (Space (m+1))) ⊆ (S : Set (Space (m+1)))) :
    mixedVolume D = 0 := by
  classical
  choose r hr hin using fun i => (D i).isCompact.isBounded.subset_ball_lt 0 (0 : Space (m+1))
  let B (i : Fin (m+1)) : Body (m+1) :=
    ⟨Metric.closedBall 0 (r i), convex_closedBall _ _, isCompact_closedBall _ _,
      ⟨0,Metric.mem_closedBall_self (hr i).le⟩⟩
  let E := s.piecewise D B
  have grow (i : Fin (m+1)) : ((s.piecewise (fun k => E k+E k) E i : Body (m+1)) : Set (Space (m+1))) ⊆
      (linearImage (stretch S) (E i) : Set (Space (m+1))) := by
    by_cases hi : i ∈ s
    · simp only [Finset.piecewise_eq_of_mem _ _ _ hi, double_eq_real_smul]
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,hx,stretch_on S (hD i hi (by simpa [E,hi] using hx))⟩
    · simpa [E,hi,B,linearImage] using ball_subset_stretch S (r i)
  have scale := mixedVolume_monotone _ (linearImage (stretch S) ∘ E) grow
  rw [mixedVolume_double_subset, mixedVolume_linearImage, stretch_det, abs_of_nonneg (by positivity)] at scale
  have lt := pow_lt_pow_right₀ (by norm_num : 1 < (2 : ℝ)) hs
  have e0 : mixedVolume E ≤ 0 := by
    by_contra! he
    exact (not_lt_of_ge scale) (mul_lt_mul_of_pos_right lt he)
  have mono := mixedVolume_monotone D E (fun i => by
    by_cases hi : i ∈ s
    · simp [E,hi]
    · simpa [E,hi,B] using (hin i).trans Metric.ball_subset_closedBall)
  obtain ⟨μ,hμ⟩ := (existsUnique_mixedAreaMeasure m (Fin.tail D)).exists
  have hpos := mixedVolume_nonneg_of_area hμ (D 0)
  rw [Fin.cons_self_tail] at hpos
  exact le_antisymm (mono.trans e0) hpos

/-- The subfamily may be translated slot by slot into the same low-dimensional
subspace. In particular, positive mixed volume imposes the dimension bound on
every subfamily of direction spaces. -/
theorem mixedVolume_eq_zero_of_deficient_translates {m : ℕ} (D : Fin (m+1) → Body (m+1))
    (s : Finset (Fin (m+1))) (S : Submodule ℝ (Space (m+1))) (v : Fin (m+1) → Space (m+1))
    (hs : Module.finrank ℝ S < s.card) (hD : ∀ i ∈ s,
      ((D i + pointBody (v i) : Body (m+1)) : Set (Space (m+1))) ⊆ (S : Set (Space (m+1)))) :
    mixedVolume D = 0 := by
  let F := fun i => D i + pointBody (v i)
  have h := mixedVolume_eq_zero_of_deficient_subfamily F s S hs hD
  rw [← Fin.cons_self_tail F] at h
  change mixedVolume (Fin.cons (D 0+pointBody (v 0))
    (fun j => Fin.tail D j + pointBody (Fin.tail v j))) = 0 at h
  rw [mixedVolume_translate_first, mixedVolume_translate_references, Fin.cons_self_tail] at h
  exact h

set_option maxHeartbeats 1200000 in
theorem essentialCollection_of_mixedVolume_pos {m : ℕ} (D : Fin (m+1) → Body (m+1))
    (hpos : 0 < mixedVolume D) : EssentialCollection D := by
  classical
  intro s
  by_contra! h
  choose p hp using fun i => (D i).nonempty
  refine hpos.ne' (mixedVolume_eq_zero_of_deficient_translates D s (collectionSpan D s)
    (fun i => -p i) h ?_)
  intro i hi
  rintro x ⟨y,hy,z,hz,rfl⟩
  have hz' : z = -p i := hz
  rw [hz']
  change y + -p i ∈ collectionSpan D s
  rw [← sub_eq_add_neg]
  have dir : y - p i ∈ (affineSpan ℝ (D i : Set (Space (m+1)))).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ (s := (D i : Set (Space (m+1)))) hy (hp i)
  have incl : (affineSpan ℝ (D i : Set (Space (m+1)))).direction ≤ collectionSpan D s :=
    Finset.le_sup (f := fun j => (affineSpan ℝ (D j : Set (Space (m+1)))).direction) hi
  exact incl dir

end AFEquality
