/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.OrderedFlatValues

/-! Ordering common flats by their intersections with rays from one point.
This avoids choosing a separate orientation for each affine plane. -/

noncomputable section
namespace AFEquality.Separator
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If the endpoints on two rays are weakly ordered in opposite ways,
the two joining segments have a common point. -/
theorem crossing_ray_segments (z u v : E) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (ac : a ≤ c) (db : d ≤ b) :
    (segment ℝ (z+a • u) (z+b • v) ∩ segment ℝ (z+c • u) (z+d • v)).Nonempty := by
  have lo := (div_le_one hc).mpr ac
  have hi := (one_le_div hd).mpr db
  obtain ⟨s,t,hs,ht,sum,value⟩ := (show (1:ℝ) ∈ segment ℝ (a/c) (b/d) by
    rw [segment_eq_Icc (lo.trans hi)]; exact ⟨lo,hi⟩)
  change s*(a/c)+t*(b/d)=1 at value
  let l := s*(a/c)
  let r := t*(b/d)
  have lsum : l+r=1 := value
  have lc : l*c=s*a := by dsimp [l]; field_simp
  have rd : r*d=t*b := by dsimp [r]; field_simp
  refine ⟨s • (z+a • u)+t • (z+b • v),⟨s,t,hs,ht,sum,rfl⟩,l,r,
    mul_nonneg hs (div_nonneg ha.le hc.le),mul_nonneg ht (div_nonneg hb.le hd.le),lsum,?_⟩
  calc
    l • (z+c • u)+r • (z+d • v) = (l+r) • z+(l*c) • u+(r*d) • v := by module
    _ = (s+t) • z+(s*a) • u+(t*b) • v := by rw [lsum,sum,lc,rd]
    _ = _ := by module

/-- Two convex patches met by the same family of positive rays either
intersect or are strictly ordered on every ray with one consistent sign. -/
theorem order_of_common_transversals {ι : Type*} (z : E) (v : ι → E) {A B : Set E}
    (hA : Convex ℝ A) (hB : Convex ℝ B) (a b : ι → ℝ)
    (pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i)
    (ma : ∀ i, z+a i • v i ∈ A) (mb : ∀ i, z+b i • v i ∈ B) :
    (∀ i, a i < b i) ∨ (∀ i, b i < a i) ∨ (A ∩ B).Nonempty := by
  classical
  by_cases lo : ∀ i, a i < b i
  · exact Or.inl lo
  by_cases hi : ∀ i, b i < a i
  · exact Or.inr (Or.inl hi)
  obtain ⟨j,ij⟩ := not_forall.mp lo
  obtain ⟨i,ji⟩ := not_forall.mp hi
  obtain ⟨x,hx,hy⟩ := crossing_ray_segments z (v i) (v j) (pa i) (pa j) (pb i) (pb j)
    (le_of_not_gt ji) (le_of_not_gt ij)
  exact Or.inr (Or.inr ⟨x,hA.segment_subset (ma i) (ma j) hx,hB.segment_subset (mb i) (mb j) hy⟩)

/-- In each probe direction the entire slope sets of a pair are ordered.
This applies also to nondifferentiable entries on the patches. -/
theorem ordered_slopes_of_common_transversals {ι α κ : Type*} (Ω : Set E) (F : κ → E → ℝ)
    (z : E) (v : ι → E) (D : α → Set E) (hD : ∀ a, Convex ℝ (D a))
    (t : α → ι → ℝ) (pos : ∀ a i, 0 < t a i)
    (hit : ∀ a i, z+t a i • v i ∈ D a)
    (K : α → κ → Set (E →L[ℝ] ℝ))
    (constant : ∀ a x, x ∈ D a → ∀ k, x ∈ Ω ∧ subgradOn Ω (F k) x = K a k) (a b : α) :
    K a = K b ∨ (∀ k p, p ∈ K a k → ∀ q, q ∈ K b k → ∀ i, p (v i) ≤ q (v i)) ∨
      (∀ k p, p ∈ K a k → ∀ q, q ∈ K b k → ∀ i, q (v i) ≤ p (v i)) := by
  have ordered (c d : α) (lt : ∀ i, t c i < t d i) (k : κ) (p) (hp : p ∈ K c k)
      (q) (hq : q ∈ K d k) (i) : p (v i) ≤ q (v i) := by
    have m := constant c _ (hit c i) k
    have n := constant d _ (hit d i) k
    exact subgradient_order_on_line (φ := F k) (lt i) ⟨m.1,m.2.symm ▸ hp⟩ ⟨n.1,n.2.symm ▸ hq⟩
  rcases order_of_common_transversals z v (hD a) (hD b) (t a) (t b) (pos a) (pos b) (hit a) (hit b)
    with lo | hi | ⟨x,hx,hy⟩
  · exact Or.inr (Or.inl (ordered a b lo))
  · exact Or.inr (Or.inr (fun k p hp q hq => ordered b a hi k q hq p hp))
  · exact Or.inl (funext fun k => (constant a x hx k).2.symm.trans (constant b x hy k).2)

end AFEquality.Separator
