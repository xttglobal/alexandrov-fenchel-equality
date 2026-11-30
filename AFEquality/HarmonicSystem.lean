/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-! Harmonic extension on the whole set of deleted rays, including singular
blocks. A solution is specified by its forcing and its projection onto the
kernel. The positive and negative parts of a solution give a maximum principle
without choosing an enumeration of the connected components. -/

noncomputable section
open Matrix Finset WithLp
open scoped Matrix RealInnerProductSpace
namespace AFEquality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem harmonic_system_unique (B : Matrix ι ι ℝ) {x y : ι → ℝ}
    (row : B *ᵥ x = B *ᵥ y)
    (component : ∀ z : ι → ℝ, B *ᵥ z = 0 → z ⬝ᵥ x = z ⬝ᵥ y) : x = y := by
  have hz : B *ᵥ (x-y) = 0 := by rw [mulVec_sub,row,sub_self]
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  rw [dotProduct_sub,component _ hz,sub_self]

private theorem harmonic_system_exists (B : Matrix ι ι ℝ) (symm : B.IsHermitian)
    (f b : ι → ℝ) (compat : ∀ z : ι → ℝ, B *ᵥ z = 0 → z ⬝ᵥ f = 0) :
    ∃ x : ι → ℝ, B *ᵥ x = f ∧ ∀ z : ι → ℝ, B *ᵥ z = 0 → z ⬝ᵥ x = z ⬝ᵥ b := by
  let L := B.toEuclideanLin
  let K := LinearMap.ker L
  have ran : LinearMap.range L = Kᗮ := by
    rw [LinearMap.orthogonal_ker, (Matrix.isSymmetric_toEuclideanLin_iff.mpr symm).adjoint_eq]
  have inside : toLp 2 f ∈ LinearMap.range L := by
    rw [ran]
    intro z hz
    have zero : B *ᵥ ofLp z = 0 := congrArg ofLp (show L z = 0 from hz)
    simpa [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] using compat _ zero
  obtain ⟨y,hy⟩ := inside
  let v := y-toLp 2 b
  let p := K.starProjection v
  have kp : L p = 0 := K.starProjection_apply_mem v
  use ofLp (y-p)
  constructor
  · exact congrArg ofLp (show L (y-p) = toLp 2 f by rw [map_sub,hy,kp,sub_zero])
  · intro z hz
    have zk : toLp 2 z ∈ K := congrArg (toLp 2) hz
    have eq := (K.sub_starProjection_mem_orthogonal v) (toLp 2 z) zk
    change ⟪toLp 2 z,v-p⟫ = 0 at eq
    simp only [v,inner_sub_right] at eq
    have orth : ⟪toLp 2 z,y-p⟫ = ⟪toLp 2 z,toLp 2 b⟫ := by rw [inner_sub_right]; linarith
    simpa [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] using orth

private theorem harmonic_system_nonnegative (B : Matrix ι ι ℝ) (psd : B.PosSemidef)
    (off : ∀ i j, i ≠ j → B i j ≤ 0) (x b : ι → ℝ) (forcing : 0 ≤ B *ᵥ x) (boundary : 0 ≤ b)
    (component : ∀ z : ι → ℝ, B *ᵥ z = 0 → z ⬝ᵥ x = z ⬝ᵥ b) : 0 ≤ x := by
  let p (i : ι) := max (x i) 0
  let n (i : ι) := max (-x i) 0
  have posp : 0 ≤ p := fun i => le_max_right _ _
  have posn : 0 ≤ n := fun i => le_max_right _ _
  have split : x = p-n := funext fun i => by
    change x i = max (x i) 0 - max (-x i) 0
    rcases le_total (x i) 0 with h|h <;> simp [h,neg_nonneg,neg_nonpos]
  have disjoint (i : ι) : n i*p i = 0 := by
    rcases le_total (x i) 0 with h|h <;> simp [n,p,h,neg_nonpos]
  have cross : n ⬝ᵥ (B *ᵥ p) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    change n i * (∑ j, B i j * p j) ≤ 0
    rw [Finset.mul_sum]
    apply Finset.sum_nonpos
    intro j _
    by_cases eq : i = j
    · subst j
      rw [mul_left_comm,disjoint,mul_zero]
    · exact mul_nonpos_of_nonneg_of_nonpos (posn i)
        (mul_nonpos_of_nonpos_of_nonneg (off i j eq) (posp j))
  have load := dotProduct_nonneg_of_nonneg posn forcing
  rw [split,mulVec_sub,dotProduct_sub] at load
  have qnonneg : 0 ≤ n ⬝ᵥ (B *ᵥ n) := by simpa using psd.dotProduct_mulVec_nonneg n
  have qzero : n ⬝ᵥ (B *ᵥ n) = 0 := by linarith
  have ker := (psd.dotProduct_mulVec_zero_iff n).mp (by simpa using qzero)
  have nn := dotProduct_nonneg_of_nonneg posn boundary
  rw [← component n ker,split,dotProduct_sub] at nn
  have disjointSum : n ⬝ᵥ p = 0 := Finset.sum_eq_zero fun i _ => disjoint i
  have nzero : n = 0 := dotProduct_self_eq_zero.mp (le_antisymm (by linarith)
    (dotProduct_nonneg_of_nonneg posn posn))
  rw [split,nzero,sub_zero]
  exact posp

/-- The nonnegative extension operator for all components at once. For a
singular Dirichlet matrix it retains exactly the kernel component of the
given values. In particular it fixes every already harmonic vector. -/
theorem exists_global_harmonic_operator (B W : Matrix ι ι ℝ) (psd : B.PosSemidef)
    (off : ∀ i j, i ≠ j → B i j ≤ 0) (edges : ∀ i j, 0 ≤ W i j)
    (compat : ∀ z : ι → ℝ, B *ᵥ z = 0 → Wᵀ *ᵥ z = 0) :
    ∃ E : Matrix ι ι ℝ, (∀ i j, 0 ≤ E i j) ∧
      (∀ b : ι → ℝ, B *ᵥ (E *ᵥ b) = W *ᵥ b) ∧
      (∀ b z : ι → ℝ, B *ᵥ z = 0 → z ⬝ᵥ (E *ᵥ b) = z ⬝ᵥ b) ∧
      (∀ b : ι → ℝ, B *ᵥ b = W *ᵥ b → E *ᵥ b = b) := by
  have ex (b : ι → ℝ) := harmonic_system_exists B psd.isHermitian (W *ᵥ b) b (by
    intro z hz
    rw [dotProduct_mulVec,← mulVec_transpose,compat z hz,zero_dotProduct])
  choose F row component using ex
  let L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := {
    toFun := F
    map_add' := fun x y => harmonic_system_unique B (by simp only [row,mulVec_add]) (by
      intro z hz
      rw [component _ z hz,dotProduct_add,dotProduct_add,component _ z hz,component _ z hz])
    map_smul' := fun t b => harmonic_system_unique B (by simpa only [row,mulVec_smul,RingHom.id_apply])
      (by intro z hz; simp only [component _ z hz,dotProduct_smul,RingHom.id_apply]) }
  let E := LinearMap.toMatrix' L
  have act (b : ι → ℝ) : E *ᵥ b = F b := LinearMap.toMatrix'_mulVec L b
  refine ⟨E,?_,fun b => (congrArg (B *ᵥ ·) (act b)).trans (row b),
    fun b z hz => by rw [act,component _ _ hz],?_⟩
  · intro i j
    let b : ι → ℝ := Pi.single j 1
    have hb : 0 ≤ b := by intro k; by_cases h : j = k <;> simp [b,Pi.single_apply,h,eq_comm]
    have forcing : 0 ≤ B *ᵥ F b := by
      rw [row]
      exact fun k => Finset.sum_nonneg fun l _ => mul_nonneg (edges k l) (hb l)
    have nonneg := harmonic_system_nonnegative B psd off (F b) b forcing hb (component b)
    have val := congrFun (act b) i
    rw [show b = Pi.single j 1 from rfl,Matrix.mulVec_single_one] at val
    change E i j = F b i at val
    exact (nonneg i).trans_eq val.symm
  · intro b hb
    rw [act]
    exact harmonic_system_unique B ((row b).trans hb.symm) (component b)

end AFEquality
