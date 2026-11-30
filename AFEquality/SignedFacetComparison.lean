/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SignedInequality
import AFEquality.DeletionEnergy

/-! Local signed Alexandrov comparisons for a possibly isotropic reference. -/

noncomputable section
namespace AFEquality
open Set Filter
open scoped Topology

/-- The orthogonal complement of a nonzero positive-cone vector is negative
semidefinite even when the vector has zero square. A positive cross pairing
detects the nonzero vector. -/
theorem primitive_nonpos_of_positive_cross {m : ℕ} (C : Fin m → Body (m+2))
    (P Q H R : Body (m+2)) (cross : 0 < afVolume H R C)
    (prim : afVolume P H C = afVolume Q H C) :
    afVolume P P C - 2*afVolume P Q C + afVolume Q Q C ≤ 0 := by
  let q := afVolume P P C - 2*afVolume P Q C + afVolume Q Q C
  let g := afVolume P R C-afVolume Q R C
  change q ≤ 0
  by_contra! pos
  have bound (s : ℝ) (hs : 0 < s) : 2*q*afVolume H R C ≤ s*g^2 := by
    have right (X : Body (m+2)) : afVolume X (H+s • R) C =
        afVolume X H C + s*afVolume X R C := by
      rw [afVolume_comm X,afVolume_perturb (mixedAreaMeasure_represents _) H R hs.le,
        afVolume_comm H X,afVolume_comm R X]
    have af := signed_alexandrov_fenchel C P Q (H+s • R)
    rw [right P,right Q,prim,afVolume_perturb (mixedAreaMeasure_represents _) H R hs.le,
      right H,right R,afVolume_comm R H] at af
    have sqH := mul_nonneg pos.le (afVolume_nonneg_of_measure (mixedAreaMeasure_represents _) H
      (C := C) (L := H))
    have sqR := mul_nonneg (mul_nonneg pos.le (sq_nonneg s))
      (afVolume_nonneg_of_measure (mixedAreaMeasure_represents _) R (C := C) (L := R))
    apply sub_nonpos.mp
    apply nonpos_of_mul_nonpos_right (a := s) _ hs
    dsimp only [q] at sqH sqR ⊢
    dsimp only [g]
    nlinarith only [af,sqH,sqR]
  have cont : Continuous (fun s : ℝ => s*g^2) := by fun_prop
  have lim : Tendsto (fun s : ℝ => s*g^2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using (cont.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have b : 2*q*afVolume H R C ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with s hs
    exact bound s hs
  exact (not_lt_of_ge b) (mul_pos (mul_pos (by norm_num) pos) cross)

theorem primitive_nonpos_of_full {m : ℕ} (C : Fin m → Body (m+2))
    (P Q R : Body (m+2)) (full : (interior (R : Set (Space (m+2)))).Nonempty)
    (prim : afVolume P R C = afVolume Q R C) :
    afVolume P P C - 2*afVolume P Q C + afVolume Q Q C ≤ 0 := by
  by_cases hc : EssentialCollection C
  · have h1 := (essentialCollection_cons_full_iff (show m+1 ≤ m+2 by omega) R full C).mpr hc
    have h2 := (essentialCollection_cons_full_iff (le_refl _) R full (Fin.cons R C)).mpr h1
    exact (primitive_signed_form_and_kernel C P Q R ((mixedVolume_pos_iff_essentialCollection _).mpr h2) prim).1
  · have vanish (S T : Body (m+2)) : afVolume S T C = 0 := by
      apply le_antisymm ?_ (afVolume_nonneg_of_measure (mixedAreaMeasure_represents _) _)
      apply le_of_not_gt
      intro hp
      exact hc (essentialCollection_tail T C (essentialCollection_tail S (Fin.cons T C)
        (essentialCollection_of_mixedVolume_pos _ hp)))
    simp only [vanish,mul_zero,sub_zero,add_zero,le_refl]

end AFEquality
