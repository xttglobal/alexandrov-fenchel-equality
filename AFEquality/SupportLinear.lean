/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SupportDetermination
import AFEquality.SupportPerturbation

noncomputable section
namespace AFEquality.FacetMatrix
open Set
open scoped RealInnerProductSpace Pointwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- Evaluation of a Minkowski-additive homogeneous functional on a conic sum. -/
theorem conic_sum_value (f : Body n → ℝ) (f0 : f 0 = 0)
    (fa : ∀ P Q, f (P+Q) = f P + f Q)
    (fs : ∀ (c : ℝ), 0 ≤ c → ∀ P, f (c • P) = c * f P)
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (X : ι → Body n) :
    f (∑ i ∈ s, w i • X i) = ∑ i ∈ s, w i * f (X i) := by
  induction s using Finset.induction_on with
  | empty => simp [f0]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, fa, fs _ (hw i), ih]

/-- Basis bodies for signed support-height perturbations. Each unit coordinate
is realized after adding a multiple of the given support vector. -/
theorem exists_support_basis (K : Body n) (u : ι → Space n) (b : ι → ℝ)
    (hb : ∀ i, 0 < b i) (he : (K : Set _) = supportRegion u b) (hk : IsPolytope K)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Bijective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫)) :
    ∃ (X : ι → Body n) (a : ι → ℝ), (∀ i, 0 < a i) ∧ (∀ i, IsPolytope (X i)) ∧
      (∀ i, faceRefines K (X i) ∧ faceRefines (X i) K) ∧
      ∀ i j, h K (u j) = b j → h (X i) (u j) = (if j=i then 1 else 0) + a i * b j := by
  choose X a ha hx hkr hrk coords using fun i : ι =>
    signed_support_realization K u b hb he hk simple (fun j => if j=i then 1 else 0)
  exact ⟨X,a,ha,hx,fun i => ⟨hkr i,hrk i⟩,coords⟩

/-- The values on convex bodies obtained by the basis perturbations
give the coefficients of every additive homogeneous functional on the entire
coarser support cone. Zero coefficients at redundant labels are permitted. -/
theorem value_from_support_basis (K : Body n) (u : ι → Space n) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion u b)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Injective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫))
    (X : ι → Body n) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hr : ∀ i, faceRefines K (X i))
    (coords : ∀ i j, h K (u j) = b j → h (X i) (u j) = (if j=i then 1 else 0) + a i * b j)
    (f : Body n → ℝ) (f0 : f 0 = 0) (fa : ∀ P Q, f (P+Q) = f P + f Q)
    (fs : ∀ (c : ℝ), 0 ≤ c → ∀ P, f (c • P) = c * f P) (P : Body n) (hP : faceRefines K P) :
    f P = ∑ i, h P (u i) * (f (X i) - a i * f K) := by
  classical
  let v := fun i => h P (u i)
  let p := fun i => max (v i) 0
  let q := fun i => max (-v i) 0
  have hp (i) : 0 ≤ p i := le_max_right _ _
  have hq (i) : 0 ≤ q i := le_max_right _ _
  have diff (i) : p i - q i = v i := by
    by_cases h : 0 ≤ v i <;> simp [p,q,le_of_not_ge, *]
  let B := fun w : ι → ℝ => ∑ i, w i • X i
  let A := fun w : ι → ℝ => ∑ i, w i * a i
  have pos (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) : 0 ≤ A w :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (ha i)
  have ref (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) : faceRefines K (B w) :=
    faceRefines.sum _ _ fun i _ => (hr i).smul (hw i)
  have supp (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (j : ι) (ht : h K (u j) = b j) :
      h (B w) (u j) = w j + A w * b j := by
    trans ∑ i, w i * h (X i) (u j)
    · exact conic_sum_value (fun Q => h Q (u j)) (h_zero _) (fun _ _ => h_add ..)
        (fun c hc Q => h_smul hc Q (u j)) Finset.univ w hw X
    simp only [coords _ _ ht, mul_add, Finset.sum_add_distrib, A, Finset.sum_mul, mul_assoc]
    congr 1
    simp [mul_ite]
  have bodies : P + B q + A p • K = B p + A q • K := by
    apply eq_of_support_on_simple_fan K _ _ u b he simple
      ((hP.add (ref q hq)).add ((faceRefines.refl K).smul (pos p hp)))
      ((ref p hp).add ((faceRefines.refl K).smul (pos q hq)))
    intro j hj
    rw [h_add, h_add, h_add, h_smul (pos p hp), h_smul (pos q hq), supp p hp j hj, supp q hq j hj, hj]
    change v j + _ + _ = _
    linarith only [diff j]
  have H := congrArg f bodies
  simp only [fa, fs _ (pos p hp), fs _ (pos q hq), B, conic_sum_value f f0 fa fs _ p hp X,
    conic_sum_value f f0 fa fs _ q hq X] at H
  rw [show (∑ i, h P (u i)*(f (X i)-a i*f K)) =
    (∑ i, p i*f (X i))-(∑ i, q i*f (X i)) - A p*f K + A q*f K by
      simp only [A,Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        change v i * _ = _
        rw [← diff i]
        ring]
  linarith only [H]

/-- Every coarser body is a Minkowski summand of a sufficiently large multiple
of a full-dimensional simple reference polytope. The complement is polytopal. -/
theorem exists_minkowski_complement_on_simple_fan (K P : Body n) (u : ι → Space n) (b : ι → ℝ)
    (hb : ∀ i, 0 < b i) (he : (K : Set _) = supportRegion u b) (hk : IsPolytope K)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Bijective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫))
    (href : faceRefines K P) :
    ∃ (c : ℝ) (T : Body n), 0 < c ∧ IsPolytope T ∧ faceRefines K T ∧ P+T = c • K := by
  obtain ⟨T,c,hc,poly,ref,_,hv⟩ := signed_support_realization K u b hb he hk simple
    (fun i => -h P (u i))
  refine ⟨c,T,hc,poly,ref,eq_of_support_on_simple_fan K _ _ u b he (fun x hx => (simple x hx).1)
    (href.add ref) ((faceRefines.refl K).smul hc.le) ?_⟩
  intro j hj
  rw [h_add,h_smul hc.le,hv j hj,hj]
  ring

end AFEquality.FacetMatrix
