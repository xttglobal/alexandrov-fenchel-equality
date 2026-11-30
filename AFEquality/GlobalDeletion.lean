/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.HarmonicSystem
import AFEquality.FacetDeletion

/-! All rows of a vertex-deletion step on a single, possibly disconnected,
hole. The mass-orthogonal Alexandrov inequality supplies both positivity and
solvability of the Dirichlet problem. -/

noncomputable section
open Matrix Finset
open scoped Matrix RealInnerProductSpace
namespace AFEquality
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def rayMask (I : Finset ι) : Matrix ι ι ℝ := diagonal (fun i => if i ∈ I then 1 else 0)

private theorem rayMask_apply (I : Finset ι) (x : ι → ℝ) (i : ι) :
    (rayMask I *ᵥ x) i = if i ∈ I then x i else 0 := by
  rw [rayMask,mulVec_diagonal]
  split <;> simp_all

private theorem rayMask_pair (I : Finset ι) (x y : ι → ℝ) :
    x ⬝ᵥ (rayMask I *ᵥ y) = (rayMask I *ᵥ x) ⬝ᵥ y := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ I <;> simp [rayMask_apply,h]

private theorem rayMask_split (I : Finset ι) (b : ι → ℝ) :
    rayMask I *ᵥ b + rayMask Iᶜ *ᵥ b = b := by
  funext i
  by_cases h : i ∈ I <;> simp [rayMask_apply,h]

/-- Extension on every deleted ray, including isolated zero rows. The
fixed-space statement yields positivity of the radius and the martingale of
the facet normals after normalising the rows. -/
theorem global_deletion_extension {n : ℕ} (A : Matrix ι ι ℝ) (hA : A.IsSymm)
    (off : ∀ i j, i ≠ j → 0 ≤ A i j) (I : Finset ι) (m : ι → ℝ)
    (hole : ∀ i ∈ I, m i = 0)
    (rigid : ∀ x : ι → ℝ, x ⬝ᵥ m = 0 →
      x ⬝ᵥ (A *ᵥ x) ≤ 0 ∧ (x ⬝ᵥ (A *ᵥ x) = 0 ↔ A *ᵥ x = 0))
    (u : ι → Sphere n) (linear : ∀ y : Space n, A *ᵥ (fun i => ⟪(u i).val,y⟫) = 0) :
    ∃ E : Matrix ι ι ℝ, (∀ i j, 0 ≤ E i j) ∧ (∀ i, ∃ j, 0 < E i j) ∧
      (∀ b i, i ∉ I → (E *ᵥ b) i = b i) ∧
      (∀ b i, i ∈ I → (A *ᵥ (E *ᵥ b)) i = 0) ∧
      (∀ b, (∀ i ∈ I, (A *ᵥ b) i = 0) → E *ᵥ b = b) := by
  let D := rayMask I
  let O := rayMask Iᶜ
  let B := -(D*A*D)
  let W := D*A*O
  have prim (z : ι → ℝ) : (D *ᵥ z) ⬝ᵥ m = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ I <;> simp [D,rayMask_apply,hi,hole]
  have action (x : ι → ℝ) : B *ᵥ x = -(D *ᵥ (A *ᵥ (D *ᵥ x))) := by
    simp only [B,neg_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc]
  have target (x : ι → ℝ) : W *ᵥ x = D *ᵥ (A *ᵥ (O *ᵥ x)) := by
    simp only [W,Matrix.mulVec_mulVec,Matrix.mul_assoc]
  have form (x : ι → ℝ) : x ⬝ᵥ (B *ᵥ x) = -((D *ᵥ x) ⬝ᵥ (A *ᵥ (D *ᵥ x))) := by
    rw [action,dotProduct_neg,rayMask_pair]
  have psd : B.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · change Bᴴ = B
      simp only [conjTranspose_eq_transpose_of_trivial,B,transpose_neg,transpose_mul,D,
        rayMask,diagonal_transpose,hA.eq,Matrix.mul_assoc]
    · intro z
      simpa only [star_trivial,form,neg_nonneg] using (rigid _ (prim z)).1
  have offB (i j : ι) (ne : i ≠ j) : B i j ≤ 0 := by
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;>
      simp [B,D,rayMask,diagonal_mul,mul_diagonal,hi,hj,off i j ne]
  have posW (i j : ι) : 0 ≤ W i j := by
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;>
      simp [W,D,O,rayMask,diagonal_mul,mul_diagonal,hi,hj]
    exact off i j (fun e => hj (e ▸ hi))
  have compat (z : ι → ℝ) (hz : B *ᵥ z = 0) : Wᵀ *ᵥ z = 0 := by
    have zero : (D *ᵥ z) ⬝ᵥ (A *ᵥ (D *ᵥ z)) = 0 := by
      have h := form z
      rw [hz,dotProduct_zero] at h
      linarith
    have h := (rigid _ (prim z)).2.mp zero
    simp only [W,transpose_mul,D,O,rayMask,diagonal_transpose,hA.eq,← Matrix.mulVec_mulVec]
    change rayMask Iᶜ *ᵥ (A *ᵥ (D *ᵥ z)) = 0
    rw [h,mulVec_zero]
  obtain ⟨E,positive,equation,components,fixed⟩ := exists_global_harmonic_operator B W psd offB posW compat
  have outside (b : ι → ℝ) (i : ι) (hi : i ∉ I) : (E *ᵥ b) i = b i := by
    have v : D *ᵥ Pi.single i 1 = 0 := by
      funext j
      by_cases e : i = j
      · subst j
        simp [D,rayMask_apply,hi]
      · simp [D,rayMask_apply,Pi.single_apply,e,Ne.symm e]
    have hz : B *ᵥ Pi.single i 1 = 0 := by simp [action,v]
    simpa using components b (Pi.single i 1) hz
  have adj (b : ι → ℝ) : O *ᵥ (E *ᵥ b) = O *ᵥ b := by
    funext i
    by_cases h : i ∈ I <;> simp [O,rayMask_apply,h,outside b i]
  have identity (b : ι → ℝ) : D *ᵥ (A *ᵥ b) = -(B *ᵥ b) + W *ᵥ b := by
    rw [action,target,neg_neg,← mulVec_add,← mulVec_add,rayMask_split]
  have keeps (b : ι → ℝ) (van : ∀ i ∈ I, (A *ᵥ b) i = 0) : E *ᵥ b = b := by
    apply fixed
    have hz : D *ᵥ (A *ᵥ b) = 0 := by
      funext i
      by_cases hi : i ∈ I <;> simp [D,rayMask_apply,hi,van]
    rw [identity] at hz
    exact neg_add_eq_zero.mp hz
  refine ⟨E,positive,?_,outside,?_,keeps⟩
  · intro i
    by_contra! noEdge
    have zero (j : ι) : E i j = 0 := le_antisymm (noEdge j) (positive i j)
    let b (j : ι) := ⟪(u j).val,(u i).val⟫
    have hb : A *ᵥ b = 0 := linear _
    have e := congrFun (keeps b fun j _ => congrFun hb j) i
    change (∑ j, E i j*b j) = b i at e
    have norm := mem_sphere_zero_iff_norm.mp (u i).property
    simpa [zero,b,real_inner_self_eq_norm_sq,norm] using e
  · intro b i hi
    have h : D *ᵥ (A *ᵥ (E *ᵥ b)) = 0 := by
      rw [identity,equation,target,target,adj,neg_add_cancel]
    simpa [D,rayMask_apply,hi] using congrFun h i

end AFEquality
