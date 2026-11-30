/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-! The finite facet-matrix induction for the Alexandrov–Fenchel inequality. -/

noncomputable section

namespace AFEquality
namespace FacetMatrix

open Matrix WithLp
open scoped Matrix BigOperators RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A symmetric ridge weight includes the reciprocal sine of the angle between
facet normals. The diagonal term corrects for displacement of the supporting
hyperplane from which the facet is viewed. -/
def ridgeMatrix (w cosine : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => w i j - if i = j then ∑ k, w i k * cosine i k else 0

/-- Multiplication by the ridge matrix is the sum of the signed support
displacements `x j - cosine i j * x i` around each facet. -/
theorem ridgeMatrix_mulVec (w cosine : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    (ridgeMatrix w cosine *ᵥ x) i = ∑ j, w i j * (x j - cosine i j * x i) := by
  change (∑ j, (w i j - if i = j then ∑ k, w i k * cosine i k else 0) * x j) = _
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, zero_mul]
  congr 1
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intros
  ring

theorem ridgeMatrix_isSymm {w : Matrix ι ι ℝ} (hs : w.IsSymm) (cosine : Matrix ι ι ℝ) :
    (ridgeMatrix w cosine).IsSymm := by
  apply IsSymm.ext
  intro i j
  by_cases hij : i = j
  · subst j; rfl
  · simp [ridgeMatrix, hij, Ne.symm hij, hs.apply i j]

theorem ridgeMatrix_offdiag {w : Matrix ι ι ℝ} (hw : ∀ i j, i ≠ j → 0 ≤ w i j)
    (cosine : Matrix ι ι ℝ) {i j : ι} (hij : i ≠ j) : 0 ≤ ridgeMatrix w cosine i j := by
  simpa only [ridgeMatrix, if_neg hij, sub_zero] using hw i j hij

theorem ridgeMatrix_connected {w : Matrix ι ι ℝ}
    (hc : ∀ i j, Relation.ReflTransGen (fun i j => i ≠ j ∧ 0 < w i j) i j)
    (cosine : Matrix ι ι ℝ) (i j : ι) :
    Relation.ReflTransGen (fun i j => 0 < ridgeMatrix w cosine i j) i j := by
  induction hc i j with
  | refl => exact .refl
  | tail _ hj ih => exact ih.tail (by simpa only [ridgeMatrix, if_neg hj.1, sub_zero] using hj.2)

omit [DecidableEq ι] in
private theorem form_comm {A : Matrix ι ι ℝ} (hs : A.IsSymm) (x y : ι → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  simpa only [hs.eq] using dotProduct_transpose_mulVec A x y

omit [DecidableEq ι] in
/-- A form which is nonpositive on a hyperplane satisfies reversed Cauchy–Schwarz
against every vector on which it is nonnegative. -/
theorem reverse_cauchy_schwarz {A : Matrix ι ι ℝ} (hs : A.IsSymm) (p : ι → ℝ)
    (hneg : ∀ z, p ⬝ᵥ z = 0 → z ⬝ᵥ (A *ᵥ z) ≤ 0) (x y : ι → ℝ)
    (hy : 0 ≤ y ⬝ᵥ (A *ᵥ y)) :
    (x ⬝ᵥ (A *ᵥ x)) * (y ⬝ᵥ (A *ᵥ y)) ≤ (x ⬝ᵥ (A *ᵥ y)) ^ 2 := by
  rcases hy.eq_or_lt with he | hp
  · rw [← he, mul_zero]; positivity
  have ha : p ⬝ᵥ y ≠ 0 := fun h => hp.not_ge (hneg y h)
  let a := p ⬝ᵥ y
  let b := p ⬝ᵥ x
  let z := a • x - b • y
  have hz : p ⬝ᵥ z = 0 := by simp only [z, dotProduct_sub, dotProduct_smul, smul_eq_mul, a, b]; ring
  have hQ := hneg z hz
  simp only [z, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, form_comm hs y x] at hQ
  have hscaled : a ^ 2 * ((x ⬝ᵥ (A *ᵥ x)) * (y ⬝ᵥ (A *ᵥ y)) - (x ⬝ᵥ (A *ᵥ y)) ^ 2) ≤ 0 := by
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg hQ hy,
      sq_nonneg (b * (y ⬝ᵥ (A *ᵥ y)) - a * (x ⬝ᵥ (A *ᵥ y)))]
  by_contra! hbad
  exact (mul_pos (sq_pos_of_ne_zero ha) (sub_pos.mpr hbad)).not_ge hscaled

omit [DecidableEq ι] in
/-- The Dirichlet identity for a symmetric matrix with a positive fixed vector.
The diagonal entries may have either sign. -/
theorem dirichlet_identity {A : Matrix ι ι ℝ} (hs : A.IsSymm) (p t : ι → ℝ)
    (hp : A *ᵥ p = p) :
    ∑ i, ∑ j, A i j * p i * p j * (t i - t j)^2 =
      2 * ((p * t) ⬝ᵥ (p * t) - (p * t) ⬝ᵥ (A *ᵥ (p * t))) := by
  have row (i : ι) : ∑ j, A i j * p j = p i := congrFun hp i
  have hdiag : ∑ i, ∑ j, A i j * p i * p j * t i ^ 2 = (p * t) ⬝ᵥ (p * t) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = (p i * t i) * (p i * t i)
    calc
      _ = (p i * t i ^ 2) * ∑ j, A i j * p j := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      _ = _ := by rw [row]; ring
  have hcol : ∑ i, ∑ j, A i j * p i * p j * t j ^ 2 = (p * t) ⬝ᵥ (p * t) := by
    rw [Finset.sum_comm, ← hdiag]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs.apply]; ring
  have hcross : ∑ i, ∑ j, A i j * p i * p j * t i * t j = (p * t) ⬝ᵥ (A *ᵥ (p * t)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = (p i * t i) * ∑ j, A i j * (p j * t j)
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  calc
    _ = (∑ i, ∑ j, A i j * p i * p j * t i ^ 2) + (∑ i, ∑ j, A i j * p i * p j * t j ^ 2) - 2 * (∑ i, ∑ j, A i j * p i * p j * t i * t j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by rw [hdiag, hcol, hcross]; ring

/-- The fixed vector spans the top eigenspace. The input graph uses precisely
positive off-diagonal coefficients and may have arbitrary diagonal entries. -/
theorem perron_bound_and_rigidity [Nonempty ι] {A : Matrix ι ι ℝ} (hs : A.IsSymm)
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < A i j) i j)
    (p : ι → ℝ) (hpos : ∀ i, 0 < p i) (hp : A *ᵥ p = p) (x : ι → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ x ∧ (x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ x → ∃ c : ℝ, x = c • p) := by
  classical
  let t := fun i => x i / p i
  have he : p * t = x := by ext i; exact mul_div_cancel₀ _ (hpos i).ne'
  have h := dirichlet_identity hs p t hp
  rw [he] at h
  let W := fun i j => A i j * p i * p j * (t i - t j)^2
  have hW (i j : ι) : 0 ≤ W i j := by
    by_cases hij : i = j
    · simp [W, hij]
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hoff i j hij) (hpos i).le) (hpos j).le) (sq_nonneg _)
  have hw : 0 ≤ ∑ i, ∑ j, W i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hW i j
  change ∑ i, ∑ j, W i j = _ at h
  constructor
  · linarith
  intro heq
  have hz : ∑ i, ∑ j, W i j = 0 := by rw [h, heq]; ring
  have edge (i j : ι) (hij : 0 < A i j) : t i = t j := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hW i j)).mp hz i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hW i j)).mp hi j (Finset.mem_univ j)
    change A i j * p i * p j * (t i - t j)^2 = 0 at hj
    have hd := (mul_eq_zero.mp hj).resolve_left (mul_pos (mul_pos hij (hpos i)) (hpos j)).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hd)
  let o : ι := Classical.choice inferInstance
  have constant (i : ι) : t o = t i := by
    induction hconn o i with
    | refl => rfl
    | tail _ hi ih => exact ih.trans (edge _ _ hi)
  refine ⟨t o, funext fun i => ?_⟩
  change x i = t o * p i
  rw [constant i]
  exact (div_mul_cancel₀ _ (hpos i).ne').symm

omit [DecidableEq ι] in
/-- Facetwise induction sums to the Bochner estimate. The weights absorb the
normalization of the mixed facet volumes. -/
theorem sum_local_inequalities (weight diagonal mixed lower : ι → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hd : ∀ i, 0 < diagonal i)
    (hlocal : ∀ i, lower i * diagonal i ≤ mixed i ^ 2) :
    (∑ i, weight i * lower i) ≤ ∑ i, weight i / diagonal i * mixed i ^ 2 := by
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ weight i * (mixed i ^ 2 / diagonal i) := mul_le_mul_of_nonneg_left ((le_div_iff₀ (hd i)).2 (hlocal i)) (hw i)
    _ = _ := by ring

omit [DecidableEq ι] in
private theorem real_inner_dot (u v : EuclideanSpace ℝ ι) :
    ⟪u, v⟫ = (⇑u ⬝ᵥ ⇑v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- A connected symmetric facet matrix with a strictly positive fixed vector
and the Bochner estimate has no positive directions orthogonal to that vector. -/
theorem nonpos_on_perron_orthogonal [Nonempty ι] {A : Matrix ι ι ℝ} (hs : A.IsSymm)
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < A i j) i j)
    (p : ι → ℝ) (hpos : ∀ i, 0 < p i) (hp : A *ᵥ p = p)
    (hbochner : ∀ v, v ⬝ᵥ (A *ᵥ v) ≤ (A *ᵥ v) ⬝ᵥ (A *ᵥ v))
    (x : ι → ℝ) (hx : p ⬝ᵥ x = 0) : x ⬝ᵥ (A *ᵥ x) ≤ 0 := by
  classical
  let hA : A.IsHermitian := isHermitian_iff_isSymm.mpr hs
  let b := hA.eigenvectorBasis
  have hspectral := b.sum_inner_mul_inner (toLp 2 x) (toLp 2 (A *ᵥ x))
  simp only [real_inner_dot] at hspectral
  change (∑ i, (x ⬝ᵥ ⇑(b i)) * (⇑(b i) ⬝ᵥ (A *ᵥ x))) = x ⬝ᵥ (A *ᵥ x) at hspectral
  rw [← hspectral]
  apply Finset.sum_nonpos
  intro i _
  let e : ι → ℝ := b i
  let l := hA.eigenvalues i
  have he : A *ᵥ e = l • e := hA.mulVec_eigenvectorBasis i
  have hunit : e ⬝ᵥ e = 1 := by
    change ⇑(b i) ⬝ᵥ ⇑(b i) = 1
    rw [← real_inner_dot, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  have term : e ⬝ᵥ (A *ᵥ x) = l * (x ⬝ᵥ e) := by
    rw [form_comm hs e x, he, dotProduct_smul, smul_eq_mul]
  change (x ⬝ᵥ e) * (e ⬝ᵥ (A *ᵥ x)) ≤ 0
  rw [term]
  by_cases hl : l ≤ 0
  · nlinarith only [mul_nonpos_of_nonpos_of_nonneg hl (sq_nonneg (x ⬝ᵥ e))]
  have hpf := perron_bound_and_rigidity hs hoff hconn p hpos hp e
  have hupper := hpf.1
  have hlower := hbochner e
  simp only [he, dotProduct_smul, smul_dotProduct, smul_eq_mul, hunit, mul_one] at hupper hlower
  have hlone : l = 1 := by
    by_contra hn
    have ht := mul_pos (lt_of_not_ge hl) (sub_pos.mpr (lt_of_le_of_ne hupper hn))
    nlinarith only [ht, hlower]
  have heq : e ⬝ᵥ (A *ᵥ e) = e ⬝ᵥ e := by rw [he, hlone, one_smul]
  obtain ⟨c, hc⟩ := hpf.2 heq
  have hz : x ⬝ᵥ e = 0 := by rw [hc, dotProduct_smul, dotProduct_comm x p, hx, smul_zero]
  rw [hz, zero_mul]

/-- Alexandrov–Fenchel for the normalized facet matrix, assuming the sitewise
induction has supplied the Bochner estimate. -/
theorem alexandrov_fenchel [Nonempty ι] {A : Matrix ι ι ℝ} (hs : A.IsSymm)
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < A i j) i j)
    (p : ι → ℝ) (hpos : ∀ i, 0 < p i) (hp : A *ᵥ p = p)
    (hbochner : ∀ v, v ⬝ᵥ (A *ᵥ v) ≤ (A *ᵥ v) ⬝ᵥ (A *ᵥ v))
    (x y : ι → ℝ) (hy : 0 ≤ y ⬝ᵥ (A *ᵥ y)) :
    (x ⬝ᵥ (A *ᵥ x)) * (y ⬝ᵥ (A *ᵥ y)) ≤ (x ⬝ᵥ (A *ᵥ y)) ^ 2 :=
  reverse_cauchy_schwarz hs p (nonpos_on_perron_orthogonal hs hoff hconn p hpos hp hbochner) x y hy

/-- The unnormalized facet Hessian. Its facetwise polarized lower-dimensional
forms supply `localDiagonal`, a scalar for each test vector and facet. The
identity `hdecomp` is the mixed-volume facet expansion with the positive support
vector first. These inputs imply AF without a spectral or hyperbolicity premise. -/
theorem alexandrov_fenchel_of_facet_induction [Nonempty ι] {M : Matrix ι ι ℝ}
    (hs : M.IsSymm) (hoff : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < M i j) i j)
    (h : ι → ℝ) (hh : ∀ i, 0 < h i) (hfacet : ∀ i, 0 < (M *ᵥ h) i)
    (localDiagonal : (ι → ℝ) → ι → ℝ)
    (hdecomp : ∀ v, v ⬝ᵥ (M *ᵥ v) = ∑ i, h i * localDiagonal v i)
    (hlower : ∀ v i, localDiagonal v i * (M *ᵥ h) i ≤ ((M *ᵥ v) i)^2)
    (x y : ι → ℝ) (hy : 0 ≤ y ⬝ᵥ (M *ᵥ y)) :
    (x ⬝ᵥ (M *ᵥ x)) * (y ⬝ᵥ (M *ᵥ y)) ≤ (x ⬝ᵥ (M *ᵥ y))^2 := by
  classical
  let d := fun i => Real.sqrt (h i / (M *ᵥ h) i)
  have hd (i) : 0 < d i := Real.sqrt_pos.2 (div_pos (hh i) (hfacet i))
  have hd2 (i) : d i ^ 2 = h i / (M *ᵥ h) i := Real.sq_sqrt (div_pos (hh i) (hfacet i)).le
  let A : Matrix ι ι ℝ := fun i j => d i * M i j * d j
  have hAs : A.IsSymm := by
    apply IsSymm.ext
    intro i j
    change d j * M j i * d i = d i * M i j * d j
    rw [hs.apply]; ring
  have hAo (i j) (hij : i ≠ j) : 0 ≤ A i j :=
    mul_nonneg (mul_nonneg (hd i).le (hoff i j hij)) (hd j).le
  have hAc (i j) : Relation.ReflTransGen (fun i j => 0 < A i j) i j := by
    induction hconn i j with
    | refl => exact .refl
    | tail _ hj ih => exact ih.tail (mul_pos (mul_pos (hd _) hj) (hd _))
  have hAact (v : ι → ℝ) (i) : (A *ᵥ v) i = d i * (M *ᵥ (d * v)) i := by
    change (∑ j, d i * M i j * d j * v j) = d i * ∑ j, M i j * (d j * v j)
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  have hform (v w : ι → ℝ) : v ⬝ᵥ (A *ᵥ w) = (d * v) ⬝ᵥ (M *ᵥ (d * w)) := by
    apply Finset.sum_congr rfl
    intro i _
    change v i * (A *ᵥ w) i = (d i * v i) * (M *ᵥ (d * w)) i
    rw [hAact]; ring
  have hcancel (v : ι → ℝ) : d * (v / d) = v := by ext i; exact mul_div_cancel₀ _ (hd i).ne'
  have hp : A *ᵥ (h / d) = h / d := by
    ext i
    rw [hAact, hcancel]
    change d i * (M *ᵥ h) i = h i / d i
    apply (eq_div_iff (hd i).ne').2
    calc
      _ = d i ^ 2 * (M *ᵥ h) i := by ring
      _ = _ := by rw [hd2, div_mul_cancel₀ _ (hfacet i).ne']
  have hboch (v : ι → ℝ) : v ⬝ᵥ (A *ᵥ v) ≤ (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
    rw [hform, hdecomp]
    refine (sum_local_inequalities h (M *ᵥ h) (M *ᵥ (d * v)) (localDiagonal (d * v))
      (fun i => (hh i).le) hfacet (hlower (d * v))).trans_eq ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [← hd2, hAact]; ring
  have hresult := alexandrov_fenchel hAs hAo hAc (h / d) (fun i => div_pos (hh i) (hd i)) hp hboch
    (x / d) (y / d) (by rw [hform, hcancel]; exact hy)
  simpa only [hform, hcancel] using hresult

end FacetMatrix
end AFEquality
