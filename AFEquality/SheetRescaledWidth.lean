/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SheetBlocks

/-! Transverse support of the rescaled contact vessels. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric
open scoped Topology

def sheetTestSlab (L M : ℝ) : Set (Space 3) :=
  sheetOpenBlock (L/12) (2*M) ∩ {x | |x 0|<L/48 ∧ |x 1|<2 ∧ 0<height x ∧ height x<1}

theorem rescaled_contact_width {Ω N V : Set (Space 3)} (op : IsOpen Ω) (cvN : Convex ℝ N) (inc : N⊆Ω)
    (ov : IsOpen V) (cvV : Convex ℝ V) {f : Space 3 → ℝ} (cv : ConvexOn ℝ Ω f)
    (aff : affineOnDoubleRulings N f) (flat : doubleRulingFlats N f)
    (η : ℕ → ℝ × ℝ → ℝ) (cont : ∀ n, ContinuousOn (η n) (sheetProjection '' N))
    (ruled : ∀ n, sheetChordFlats N f (η n)) (pos : ∀ n x, x∈N → 0<η n (sheetProjection x))
    (shrinks : ∀ x∈N, Tendsto (fun n => η n (sheetProjection x)) atTop (𝓝 0))
    {n : ℕ} {L M a H c δ : ℝ} (lp : 0<L) (mp : 0<M) (dp : 0<δ)
    (wide : 2+32*H/L ≤ M) (tall : H+L/2*(2+32*H/L) ≤ M)
    (upper : ∀ y∈N, η n (sheetProjection y) ≤ H*δ)
    (lower : ∀ y∈N, δ ≤ η n (sheetProjection y))
    (patch : ∀ s∈Icc (-L) L, ∀ t∈Icc (-4*a) (4*a), gridPoint s t∈N)
    (window : sheetOpenBlock (L/12) (2*M)⊆V) (into : MapsTo (sheetDilation c δ) V N)
    (row : ∀ x∈V, (sheetDilation c δ x) 1∈Icc (-4*a) (4*a))
    {C : Set (Space 3)} (sub : C ⊆ sheetTestSlab L M) {x : Space 3}
    (hit : x∈contactVessel V C (f ∘ sheetDilation c δ))
    (xd : x∈sheetOpenBlock (L/12) (2*M)) (xs : |x 0|<L/24) : x∈sheetBlock (L/24) M := by
  let P := sheetDilation c δ
  have cover : C⊆V := fun y h => window (sub h).1
  have contact := contactVessel_sheetDilation op ov cvV cv c δ dp.ne' (fun y h => inc (into h)) cover hit
  have core (y) (h : y∈P '' C) : y∈N ∧ 0<height y ∧ height y<η n (sheetProjection y) ∧ |y 0|≤L/2 ∧ |y 1-c|≤2*δ := by
    obtain ⟨u,uc,rfl⟩ := h
    have hu := (sub uc).2
    have un := into (cover uc)
    refine ⟨un,by simpa [P] using mul_pos dp hu.2.2.1,?_,?_,?_⟩
    · rw [show height (P u)=δ*height u from height_sheetDilation ..]
      exact (mul_lt_of_lt_one_right dp hu.2.2.2).trans_le (lower _ un)
    · simp only [P,sheetDilation,xyz_first]
      linarith [hu.1]
    · simp only [P,sheetDilation,xyz_second,add_sub_cancel_left,abs_mul,abs_of_pos dp]
      nlinarith only [mul_le_mul_of_nonneg_left hu.2.1.le dp.le]
  have between (u) (hu : u∈P '' C) (t) (ht : t∈uIcc (u 1) ((P x) 1)) (s) (hs : s∈Icc (-L) L) : gridPoint s t∈N := by
    obtain ⟨y,hy,rfl⟩ := hu
    exact patch _ hs _ (uIcc_subset_Icc (row y (cover hy)) (row x (window xd)) ht)
  have h := contactVessel_centered_bounds cv cvN inc aff flat η cont ruled pos shrinks lp core upper contact
    (into (window xd)) (show |(P x) 0|≤L/2 by simp only [P,sheetDilation,xyz_first]; linarith) between
  have yn : |x 1| ≤ 2+32*H/L := by
    have bd := h.2.2.1
    simp only [P,sheetDilation,xyz_second,add_sub_cancel_left,abs_mul,abs_of_pos dp] at bd
    apply (le_of_mul_le_mul_left _ dp)
    calc δ*|x 1| ≤ _ := bd
         _ = _ := by ring
  have zn := h.2.2.2
  simp only [P,sheetDilation,xyz_third,xyz_first,add_sub_cancel_left,abs_mul,abs_of_pos dp] at zn
  refine ⟨xs.le,yn.trans wide,?_⟩
  apply (le_of_mul_le_mul_left _ dp)
  calc δ*|x 2| ≤ _ := zn
       _ = δ*(H+ |x 0| *(2+32*H/L)) := by ring
       _ ≤ δ*M := by
         apply mul_le_mul_of_nonneg_left _ dp.le
         have := mul_le_mul_of_nonneg_right (show |x 0|≤L/2 by linarith) ((abs_nonneg _).trans yn)
         linarith

end AFEquality.Parabolic

