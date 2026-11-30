/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledSlopeValues
import AFEquality.RuledSeparatorChoice
import AFEquality.CommonFlatNull

/-! The joint separator values carried by the ruled surface. -/

noncomputable section
namespace AFEquality.Parabolic
open Set MeasureTheory Filter
open scoped Topology

private theorem grid_chord (W t a : ℝ) :
    (1-a) • gridPoint (-W) t + a • gridPoint W t = gridPoint ((1-a)*(-W)+a*W) t := by
  ext i
  fin_cases i <;> simp [gridPoint,PiLp.add_apply,PiLp.smul_apply] <;> ring

/-- At an interior point of an affine ruling, every subgradient belongs
to the central fiber used by the two monotone probes. -/
theorem AffineRuledWindow.interior_slopes {Ω N : Set (Space 3)} {J : Set ℝ} {W : ℝ} {F : Space 3 → ℝ}
    (H : AffineRuledWindow Ω N F J W) (ho : IsOpen Ω) (hf : ConvexOn ℝ Ω F) (cv : Convex ℝ N) (inc : N ⊆ Ω)
    {t : ℝ} (ht : t ∈ J) {s : ℝ} (hs : |s|<W) : subgradOn Ω F (gridPoint s t) ⊆ ruledFiber Ω F t := by
  intro p hp
  obtain ⟨lo,hi⟩ := abs_lt.mp hs
  have pos : 0<W := (abs_nonneg s).trans_lt hs
  let a := (s+W)/(2*W)
  have ap : 0<a := div_pos (by linarith) (by positivity)
  have al : a<1 := (div_lt_one (by positivity : 0<2*W)).mpr (by linarith)
  have bary : (1-a) • gridPoint (-W) t + a • gridPoint W t = gridPoint s t := by
    rw [grid_chord]
    congr 1
    dsimp [a]
    field_simp
    ring
  have origin := H.center cv ht
  obtain ⟨p₀,h₀⟩ := subgradOn_nonempty ho hf (inc origin)
  obtain ⟨left,right⟩ := H.contacts inc ht h₀
  have fv := contact_affine hf left right (sub_nonneg.mpr al.le) ap.le (sub_add_cancel _ _)
  rw [bary] at fv
  let v : Fin 2 → Space 3 := ![gridPoint (-W) t,gridPoint W t]
  let w : Fin 2 → ℝ := ![1-a,a]
  have vertices := contact_vertices_of_affine_combination
    (show gridPoint s t ∈ contactSet Ω F p from ⟨bary ▸ hf.1 left.1 right.1 (sub_nonneg.mpr al.le) ap.le (sub_add_cancel _ _),hp⟩)
    v (fun i => by fin_cases i; exact left.1; exact right.1) w (fun i => by fin_cases i; exact sub_pos.mpr al; exact ap)
    (by simp [w,Fin.sum_univ_two]) (by simpa [w,v,Fin.sum_univ_two] using bary) (by simpa [w,v,Fin.sum_univ_two] using fv.symm)
  have mid := (convex_contactSet hf p) (vertices 0) (vertices 1) (a:=(1/2:ℝ)) (b:=(1/2:ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have center : (1/2:ℝ) • gridPoint (-W) t + (1/2:ℝ) • gridPoint W t = gridPoint 0 t := by
    convert grid_chord W t (1/2) using 1 <;> ring_nf
  change _ • gridPoint (-W) t + _ • gridPoint W t ∈ contactSet Ω F p at mid
  rw [center] at mid
  exact mid.2

/-- Joint three-dimensional separator values on the ruled piece form a
Lebesgue-null set. The odd function's slope values are unrestricted. -/
theorem ruled_piece_values_null {Ω N : Set (Space 3)} {J : Set ℝ} {W : ℝ} (hW : 0<W)
    (ho : IsOpen Ω) (cv : Convex ℝ N) (inc : N ⊆ Ω) (compact : IsCompact J)
    (o : Fin 3) (F : Fin 3 → Space 3 → ℝ) (hf : ∀ k, ConvexOn ℝ Ω (F (o.succAbove k)))
    (win : ∀ k, AffineRuledWindow Ω N (F (o.succAbove k)) J W)
    (ξ : Fin 3 → RuledSlope → ℝ) (lip : ∀ k, LocallyLipschitz (ξ (o.succAbove k)))
    (flat : ∀ t ∈ J, (ξ (o.succAbove 0) '' ruledFiber Ω (F (o.succAbove 0)) t).Subsingleton ∨
      (ξ (o.succAbove 1) '' ruledFiber Ω (F (o.succAbove 1)) t).Subsingleton) :
    volume {c : Fin 3 → ℝ | ∃ t ∈ J, ∃ s : ℝ, |s|<W ∧ ∀ i, c i ∈ ξ i '' subgradOn Ω (F i) (gridPoint s t)} = 0 := by
  let K (k : Fin 2) := ruledFiber Ω (F (o.succAbove k))
  let ζ (k : Fin 2) := ξ (o.succAbove k)
  let R := ⋃ t ∈ J, (ζ 0 '' K 0 t) ×ˢ (ζ 1 '' K 1 t)
  have ends (t) (ht : t ∈ J) := And.intro (inc ((win 0).left t ht)) (inc ((win 0).right t ht))
  choose D control using fun k => rulingSlope_monotone_after_linear ho compact hW ends _ (hf k)
  have null : volume R = 0 := null_ruled_slope_pairs J hW Ω _ K D ends
    (fun k t ht p hp => ⟨((win k).contacts inc ht hp).1.2,((win k).contacts inc ht hp).2.2⟩)
    (fun k _ hs _ ht st => control k hs ht st.le) ζ lip flat
  let T := MeasurableEquiv.piFinTwo (fun _ => ℝ) ⁻¹' R
  have ht : volume T = 0 := (volume_preserving_piFinTwo (fun _ => ℝ)).quasiMeasurePreserving.preimage_null null
  have prod : volume ((univ : Set ℝ) ×ˢ T) = 0 := by rw [Measure.volume_eq_prod,Measure.prod_prod,ht,mul_zero]
  apply measure_mono_null _ ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) o).quasiMeasurePreserving.preimage_null prod)
  rintro c ⟨t,tj,s,sw,h⟩
  refine ⟨trivial,mem_iUnion₂.mpr ⟨t,tj,?_,?_⟩⟩
  · exact image_mono ((win 0).interior_slopes ho (hf 0) cv inc tj sw) (h _)
  · exact image_mono ((win 1).interior_slopes ho (hf 1) cv inc tj sw) (h _)

/-- On the part of the quadric inside the parabolic box, the attained separator
values form a null set. The odd entry and its values may be arbitrary. -/
theorem RuledSeparatorPair.null_quadric_values {Ω N : Set (Space 3)} {J : Set ℝ} {W r : ℝ}
    {u f g : Space 3 → ℝ} (P : RuledSeparatorPair Ω f g J r) (odd : RuledSlope → ℝ)
    (ho : IsOpen Ω) (cv : Convex ℝ N) (inc : N ⊆ Ω) (compact : IsCompact J) (hW : 0<W) (small : r<W)
    (window : Icc (-r) r ⊆ J) (hf : ConvexOn ℝ Ω f) (hg : ConvexOn ℝ Ω g)
    (hwf : AffineRuledWindow Ω N f J W) (hwg : AffineRuledWindow Ω N g J W) :
    volume {c : Fin 3 → ℝ | ∃ x ∈ parabolicBox r, height x=0 ∧ c 0 ∈ odd '' subgradOn Ω u x ∧
      c 1 ∈ P.first.toFun '' subgradOn Ω f x ∧ c 2 ∈ P.second.toFun '' subgradOn Ω g x} = 0 := by
  let F : Fin 3 → Space 3 → ℝ := ![u,f,g]
  let ξ : Fin 3 → RuledSlope → ℝ := ![odd,P.first.toFun,P.second.toFun]
  have functions (j : Fin 2) : ConvexOn ℝ Ω (F ((0 : Fin 3).succAbove j)) := by fin_cases j; exact hf; exact hg
  have wr (j : Fin 2) : AffineRuledWindow Ω N (F ((0 : Fin 3).succAbove j)) J W := by fin_cases j; exact hwf; exact hwg
  have lip (j : Fin 2) : LocallyLipschitz (ξ ((0 : Fin 3).succAbove j)) := by
    fin_cases j
    · exact P.first.lipschitz.choose_spec.locallyLipschitz
    · exact P.second.lipschitz.choose_spec.locallyLipschitz
  have n := ruled_piece_values_null hW ho cv inc compact 0 F functions wr ξ lip (fun _ ht => P.flat ht)
  apply measure_mono_null _ n
  rintro c ⟨x,hx,h,uz,fz,gz⟩
  have point : gridPoint (x 0) (x 1) = x := by
    ext i
    fin_cases i <;> simp [gridPoint]
    exact (sub_eq_zero.mp h).symm
  refine ⟨x 1,window (abs_le.mp hx.2.1),x 0,hx.1.trans_lt small,?_⟩
  intro i
  rw [point]
  fin_cases i
  · exact uz
  · exact fz
  · exact gz

end AFEquality.Parabolic
