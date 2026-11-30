/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledEnvelopeCrossing
import AFEquality.RulingGapAffineTransport
import AFEquality.SharedLowChords

/-! The ruled piece gives the signed side, affine rulings and
two-sided flat tests used to close either double wall. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter
open scoped Topology

theorem RuledPiece.contact_side {Ω P N : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ}
    (piece : RuledPiece Ω P F) (cvN : Convex ℝ N) (inc : N ⊆ Ω)
    (adapt : ∀ x ∈ N, height x=0 → x ∈ P) (i : Fin 3) (cf : ConvexOn ℝ Ω (F i))
    (p : Space 3 →L[ℝ] ℝ) :
    (∀ x ∈ contactSet Ω (F i) p ∩ N, 0 ≤ height x) ∨
      (∀ x ∈ contactSet Ω (F i) p ∩ N, height x ≤ 0) := by
  apply contact_one_side cf _ p
  intro a ha b hb t ht level aff
  have along (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : chord s a b ∈ N :=
    cvN ha hb (sub_nonneg.mpr hs.2) hs.1 (by ring)
  exact graph_chord_same_ruling ht (fun s hs => inc (along s hs)) aff i
    (fun d hd => (piece.ruling i _ (adapt _ (along t (Ioo_subset_Icc_self ht)) level) d).mp hd)

theorem RuledPiece.germ_direction {Ω P N : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ}
    (piece : RuledPiece Ω P F) (op : IsOpen Ω) (inc : N ⊆ Ω)
    (adapt : ∀ x ∈ N, height x=0 → x ∈ P) (i : Fin 3) {x : Space 3}
    (inside : x ∈ N) (level : height x=0) (v : Space 3)
    (germ : ∀ᶠ t : ℝ in 𝓝 0, F i (x+t • v)+F i (x-t • v)=2*F i x) :
    graphRulingDirection i x v := by
  have near (l : ℝ → Space 3) (c : Continuous l) (at0 : l 0=x) : ∀ᶠ t in 𝓝 (0:ℝ), l t ∈ Ω :=
    (c.tendsto 0) (at0 ▸ op.mem_nhds (inc inside))
  have plus := near (fun t => x+t • v) (by fun_prop) (by simp)
  have minus := near (fun t => x-t • v) (by fun_prop) (by simp)
  have gt : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  obtain ⟨t,pos,eq,a,b⟩ := (gt.and ((germ.and (plus.and minus)).filter_mono nhdsWithin_le_nhds)).exists
  exact (piece.ruling i x (adapt x inside level) v).mp ⟨t,pos,a,b,eq⟩

theorem RuledPiece.double_affinity {Ω P N : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ}
    (piece : RuledPiece Ω P F) (op : IsOpen Ω) (cvN : Convex ℝ N) (inc : N ⊆ Ω)
    (adapt : ∀ x ∈ N, height x=0 → x ∈ P) {i : Fin 3} (odd : i ≠ 0)
    (cf : ConvexOn ℝ Ω (F i)) :
    affineOnDoubleRulings N (F i) ∧ doubleRulingFlats N (F i) := by
  constructor
  · apply affineOnDoubleRulings_of_flatDirections op cf cvN inc
    intro s t mem
    apply (piece.ruling i _ (adapt _ mem (by simp [height,gridPoint])) _).mpr
    simp [graphRulingDirection,odd,Parabolic.ruling,gridPoint]
  · intro z hz level d germ
    have dir := piece.germ_direction op inc adapt i hz level d germ
    rw [graphRulingDirection,if_neg odd] at dir
    exact dir.1

theorem RuledPiece.odd_affinity {Ω P N : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ}
    (piece : RuledPiece Ω P F) (op : IsOpen Ω) (cvN : Convex ℝ N) (inc : N ⊆ Ω)
    (adapt : ∀ x ∈ N, height x=0 → x ∈ P) (cf : ConvexOn ℝ Ω (F 0)) :
    (∀ s : ℝ, ∃ a b : ℝ, ∀ t, gridPoint s t ∈ N → F 0 (gridPoint s t)=a*t+b) ∧
    (∀ x ∈ N, height x=0 → ∀ d : Space 3,
      (∀ᶠ t : ℝ in 𝓝 0, F 0 (x+t • d)+F 0 (x-t • d)=2*F 0 x) → d 0=0) := by
  constructor
  · let e := swapHorizontal
    have rows : affineOnDoubleRulings (e ⁻¹' N) (F 0 ∘ e) := by
      apply affineOnDoubleRulings_of_flatDirections (op.preimage e.continuous)
        (cf.comp_affineMap e.toLinearEquiv.toAffineMap) (cvN.affine_preimage e.toLinearEquiv.toAffineMap) (preimage_mono inc)
      intro s t mem
      apply (flatDirections_pullback e.toContinuousLinearEquiv Ω (F 0) _ _).mpr
      change swapHorizontal (gridPoint s t) ∈ N at mem
      change swapHorizontal (Parabolic.ruling t) ∈ flatDirectionsOn Ω (F 0) (swapHorizontal (gridPoint s t))
      rw [swap_gridPoint] at mem ⊢
      apply (piece.ruling 0 _ (adapt _ mem (by simp [height,gridPoint])) _).mpr
      change xyz 1 0 t 1=0 ∧ xyz 1 0 t 2=gridPoint t s 0*xyz 1 0 t 0
      simp [gridPoint]
    intro s
    obtain ⟨a,b,row⟩ := rows s
    refine ⟨a,b,fun t ht => ?_⟩
    have hm : gridPoint t s ∈ e ⁻¹' N := by change swapHorizontal (gridPoint t s) ∈ N; rwa [swap_gridPoint]
    have eq := row t hm
    change F 0 (swapHorizontal (gridPoint t s))=a*t+b at eq
    rwa [swap_gridPoint] at eq
  · intro x hx level d germ
    have dir := piece.germ_direction op inc adapt 0 hx level d germ
    rw [graphRulingDirection,if_pos rfl] at dir
    exact dir.1

end AFEquality.Parabolic
