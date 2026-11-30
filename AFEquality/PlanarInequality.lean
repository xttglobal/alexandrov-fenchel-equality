/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.Statements
import AFEquality.Extrusion
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-! Planar Alexandrov–Fenchel by pairing parallel interval slices. -/

noncomputable section

namespace AFEquality
namespace Planar

open Set MeasureTheory
open scoped Pointwise

private def fiber (S : Set (ℝ × ℝ)) (x : ℝ) : Set ℝ := (fun y => (x,y)) ⁻¹' S
private def width (S : Set (ℝ × ℝ)) (x : ℝ) := volume.real (fiber S x)

private theorem fiber_compact {S : Set (ℝ × ℝ)} (hs : IsCompact S) (x : ℝ) : IsCompact (fiber S x) :=
  (hs.image continuous_snd).of_isClosed_subset (hs.isClosed.preimage (Continuous.prodMk_right x))
    (fun y hy => ⟨(x,y),hy,rfl⟩)

private theorem exists_interval {S : Set ℝ} (hs : IsCompact S) (hc : Convex ℝ S) (hn : S.Nonempty) :
    ∃ a b : ℝ, a ≤ b ∧ S = Icc a b :=
  ⟨sInf S, sSup S, csInf_le_csSup hn hs.bddBelow hs.bddAbove, eq_Icc_of_connected_compact (hc.isConnected hn) hs⟩

private theorem fiber_interval {S : Set (ℝ × ℝ)} (hs : IsCompact S) (hc : Convex ℝ S) {x : ℝ}
    (hx : x ∈ Prod.fst '' S) : ∃ a b : ℝ, a ≤ b ∧ fiber S x = Icc a b := by
  obtain ⟨⟨u,y⟩,hy,rfl⟩ := hx
  apply exists_interval (fiber_compact hs u) _ ⟨y,hy⟩
  intro v hv w hw a b ha hb hab
  change (u, a • v + b • w) ∈ S
  convert hc hv hw ha hb hab using 1
  ext <;> simp
  rw [← add_mul, hab, one_mul]

private theorem integral_width {S : Set (ℝ × ℝ)} (hs : IsCompact S) :
    Integrable (width S) ∧ (∫ x, width S x) = volume.real S := by
  have hi : Integrable (S.indicator (1 : ℝ × ℝ → ℝ)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, integrable_indicator_iff hs.measurableSet]
    exact integrableOn_const hs.measure_lt_top.ne
  have he (x : ℝ) : (∫ y : ℝ, S.indicator (1 : ℝ × ℝ → ℝ) (x,y)) = width S x :=
    integral_indicator_one (hs.measurableSet.preimage (by fun_prop : Measurable (fun y : ℝ => (x,y))))
  constructor
  · simpa only [he] using hi.integral_prod_left
  · rw [← integral_indicator_one hs.measurableSet, Measure.volume_eq_prod, integral_prod _ hi]
    simp_rw [he]

private theorem width_add {S T : Set (ℝ × ℝ)} (hs : IsCompact S) (ht : IsCompact T)
    (hsc : Convex ℝ S) (htc : Convex ℝ T) {x y : ℝ}
    (hx : x ∈ Prod.fst '' S) (hy : y ∈ Prod.fst '' T) :
    width S x + width T y ≤ width (S+T) (x+y) := by
  obtain ⟨a,b,hab,he⟩ := fiber_interval hs hsc hx
  obtain ⟨c,d,hcd,hf⟩ := fiber_interval ht htc hy
  have inc : Icc (a+c) (b+d) ⊆ fiber (S+T) (x+y) := by
    rintro z ⟨hz,hz'⟩
    by_cases h : z ≤ b+c
    · have hu : z-c ∈ fiber S x := he ▸ ⟨by linarith, by linarith⟩
      have hv : c ∈ fiber T y := hf ▸ ⟨le_rfl,hcd⟩
      exact ⟨(x,z-c),hu,(y,c),hv,by ext <;> simp⟩
    · have hu : b ∈ fiber S x := he ▸ ⟨hab,le_rfl⟩
      have hv : z-b ∈ fiber T y := hf ▸ ⟨by linarith,by linarith⟩
      exact ⟨(x,b),hu,(y,z-b),hv,by ext <;> simp⟩
  have H := measureReal_mono (μ := volume) inc (fiber_compact (hs.add ht) _).measure_lt_top.ne
  simp only [width, he, hf, Real.volume_real_Icc_of_le hab, Real.volume_real_Icc_of_le hcd]
  rw [Real.volume_real_Icc_of_le (add_le_add hab hcd)] at H
  linarith

private theorem outside {S : Set (ℝ × ℝ)} {x : ℝ} (hx : x ∉ Prod.fst '' S) : width S x = 0 := by
  have he : fiber S x = ∅ := eq_empty_iff_forall_notMem.mpr (fun y hy => hx ⟨(x,y),hy,rfl⟩)
  simp [width, he]

private theorem affine_integral {S : Set (ℝ × ℝ)} (hs : IsCompact S) {r : ℝ} (hr : 0 < r) (a : ℝ) :
    Integrable (fun t : ℝ => width S (a + r*t)) ∧
    (∫ t : ℝ, width S (a + r*t)) = volume.real S / r := by
  have hi := (measurePreserving_add_left volume a).integrable_comp_of_integrable (integral_width hs).1
  constructor
  · exact (integrable_comp_mul_left_iff (fun z => width S (a+z)) hr.ne').2 hi
  · rw [Measure.integral_comp_mul_left (fun z => width S (a+z)), integral_add_left_eq_self,
      abs_of_pos (inv_pos.mpr hr), (integral_width hs).2]
    simp [div_eq_inv_mul]

private theorem shadow {S : Set (ℝ × ℝ)} (hs : IsCompact S) (hsc : Convex ℝ S) (hn : S.Nonempty) :
    ∃ a b : ℝ, a ≤ b ∧ Prod.fst '' S = Icc a b :=
  exists_interval (hs.image continuous_fst) (hsc.linear_image (LinearMap.fst ℝ ℝ ℝ)) (hn.image _)

private theorem area_zero_of_shadow_point {S : Set (ℝ × ℝ)} {a : ℝ}
    (hs : Prod.fst '' S = Icc a a) : volume.real S = 0 := by
  have inc : S ⊆ ({a} : Set ℝ) ×ˢ (univ : Set ℝ) := by
    intro p hp
    have hx : p.1 ∈ Icc a a := hs ▸ ⟨p,hp,rfl⟩
    exact ⟨le_antisymm hx.2 hx.1, mem_univ _⟩
  have hz := measure_mono_null inc (by simp [Measure.volume_eq_prod] : volume (({a} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0)
  simp [measureReal_def, hz]

/-- The planar slice bound for bodies with positive horizontal widths. -/
theorem bonnesen {S T : Set (ℝ × ℝ)} (hs : IsCompact S) (ht : IsCompact T)
    (hsc : Convex ℝ S) (htc : Convex ℝ T) {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hS : Prod.fst '' S = Icc a b) (hT : Prod.fst '' T = Icc c d) :
    volume.real S / (b-a) + volume.real T / (d-c) ≤ volume.real (S+T) / ((b-a)+(d-c)) := by
  have hw := sub_pos.mpr hab
  have hv := sub_pos.mpr hcd
  have ha := affine_integral hs hw a
  have hb := affine_integral ht hv c
  have hc := affine_integral (hs.add ht) (add_pos hw hv) (a+c)
  rw [←ha.2, ←hb.2, ←hc.2, ←integral_add ha.1 hb.1]
  apply integral_mono (ha.1.add hb.1) hc.1
  intro t
  change width S (a+(b-a)*t) + width T (c+(d-c)*t) ≤ width (S+T) ((a+c)+((b-a)+(d-c))*t)
  have pos_iff (l w : ℝ) (hw : 0 < w) : l+w*t ∈ Icc l (l+w) ↔ t ∈ Icc 0 1 := by
    simp only [mem_Icc, le_add_iff_nonneg_right, add_le_add_iff_left, mul_nonneg_iff_of_pos_left hw]
    exact and_congr_right fun _ => by simpa only [mul_one] using (mul_le_mul_iff_right₀ hw : w*t ≤ w*1 ↔ t ≤ 1)
  have haend : a+(b-a) = b := by ring
  have hcend : c+(d-c) = d := by ring
  have eS : a+(b-a)*t ∈ Prod.fst '' S ↔ t ∈ Icc 0 1 := by simpa only [hS, haend] using pos_iff a (b-a) hw
  have eT : c+(d-c)*t ∈ Prod.fst '' T ↔ t ∈ Icc 0 1 := by simpa only [hT, hcend] using pos_iff c (d-c) hv
  by_cases h : t ∈ Icc (0 : ℝ) 1
  · rw [show (a+c)+((b-a)+(d-c))*t = (a+(b-a)*t)+(c+(d-c)*t) by ring]
    exact width_add hs ht hsc htc (eS.2 h) (eT.2 h)
  · rw [outside (fun hx => h (eS.1 hx)), outside (fun hy => h (eT.1 hy)), add_zero]
    exact ENNReal.toReal_nonneg

private theorem mixed_area_bound {S T : Set (ℝ × ℝ)} (hs : IsCompact S) (ht : IsCompact T)
    (hsc : Convex ℝ S) (htc : Convex ℝ T) (hne : S.Nonempty) (htne : T.Nonempty) :
    volume.real S * volume.real T ≤ ((volume.real (S+T) - volume.real S - volume.real T)/2)^2 := by
  obtain ⟨a,b,hab,hS⟩ := shadow hs hsc hne
  obtain ⟨c,d,hcd,hT⟩ := shadow ht htc htne
  rcases hab.eq_or_lt with rfl | hab
  · rw [area_zero_of_shadow_point hS, zero_mul]; positivity
  rcases hcd.eq_or_lt with rfl | hcd
  · rw [area_zero_of_shadow_point hT, mul_zero]; positivity
  let A := volume.real S
  let B := volume.real T
  let C := volume.real (S+T) - A - B
  let w := b-a
  let v := d-c
  have hw : 0 < w := sub_pos.mpr hab
  have hv : 0 < v := sub_pos.mpr hcd
  have H := (le_div_iff₀ (add_pos hw hv)).mp (bonnesen hs ht hsc htc hab hcd hS hT)
  let u := A*v/w
  let z := B*w/v
  have he : (A/w + B/v)*(w+v) = A + B + (u+z) := by dsimp [u,z]; field_simp; ring
  change (A/w+B/v)*(w+v) ≤ _ at H
  rw [he] at H
  have hC : u+z ≤ C := by dsimp [C]; linarith
  have hu : 0 ≤ u := div_nonneg (mul_nonneg ENNReal.toReal_nonneg hv.le) hw.le
  have hz : 0 ≤ z := div_nonneg (mul_nonneg ENNReal.toReal_nonneg hw.le) hv.le
  have hp : u*z = A*B := by dsimp [u,z]; field_simp
  change A*B ≤ (C/2)^2
  nlinarith only [mul_self_le_mul_self (add_nonneg hu hz) hC, sq_nonneg (u-z), hp]

private def coord : Space 2 →ₗ[ℝ] ℝ × ℝ where
  toFun x := (x 0,x 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem coord_volume (K : Body 2) : volume.real (coord '' (K : Set _)) = bodyVolume K := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  change (volume (e '' (K : Set _))).toReal = _
  rw [MeasurableEquiv.image_eq_preimage_symm, hp.symm.measure_preimage_equiv]
  rfl

private theorem afVolume_eq (K L : Body 2) (C : Fin 0 → Body 2) :
    afVolume K L C = (bodyVolume (K+L) - bodyVolume K - bodyVolume L)/2 := by
  have hz : bodyVolume (0 : Body 2) = 0 := by
    change (volume ({0} : Set (Space 2))).toReal = 0
    simp
  simp [afVolume, mixedVolume, volumeDifferences, fwdDiff, hz, Nat.factorial]

private theorem afVolume_self (K : Body 2) (C : Fin 0 → Body 2) : afVolume K K C = bodyVolume K := by
  rw [afVolume_eq, ← two_nsmul, bodyVolume_nsmul]
  norm_num; ring

/-- The ordinary planar Alexandrov–Fenchel inequality for arbitrary compact
convex bodies, including segments and points. -/
theorem alexandrov_fenchel (K L : Body 2) (C : Fin 0 → Body 2) :
    afVolume K K C * afVolume L L C ≤ afVolume K L C ^ 2 := by
  rw [afVolume_self, afVolume_self, afVolume_eq]
  have h := mixed_area_bound (K.isCompact.image coord.continuous_of_finiteDimensional)
    (L.isCompact.image coord.continuous_of_finiteDimensional) (K.convex.linear_image coord)
    (L.convex.linear_image coord) (K.nonempty.image coord) (L.nonempty.image coord)
  rw [← Set.image_add coord] at h
  rw [← ConvexBody.coe_add, coord_volume, coord_volume, coord_volume] at h
  exact h

end Planar

namespace Extrusion

open scoped NNReal

/-- Projecting away a segment in a reference slot removes one dimension from
all three mixed volumes in AF, with the same factor. -/
theorem afVolume_axisSegment_reference {m : ℕ} (i : Fin (m+3)) (r : ℝ≥0)
    (K L : Body (m+3)) (D : Fin m → Body (m+3)) :
    ((m+3 : ℕ) : ℝ) * afVolume K L (Fin.cons (axisSegment i r) D) =
      (r : ℝ) * afVolume (project i K) (project i L) (project i ∘ D) := by
  have swap : afVolume K L (Fin.cons (axisSegment i r) D) =
      mixedVolume (Fin.cons (axisSegment i r) (Fin.cons K (Fin.cons L D))) := by
    unfold afVolume mixedVolume
    simp only [List.ofFn_cons]
    rw [volumeDifferences_perm (((List.Perm.swap _ _ _).cons K).trans (List.Perm.swap _ _ _))]
  rw [swap, mixedVolume_axisSegment]
  simp only [Fin.comp_cons, afVolume]

/-- AF lifts through a segment reference even when its length is zero or some
of the other bodies are flat. -/
theorem alexandrov_fenchel_axisSegment_reference {m : ℕ} (i : Fin (m+3)) (r : ℝ≥0)
    (K L : Body (m+3)) (D : Fin m → Body (m+3))
    (h : afVolume (project i K) (project i K) (project i ∘ D) *
      afVolume (project i L) (project i L) (project i ∘ D) ≤
      afVolume (project i K) (project i L) (project i ∘ D)^2) :
    afVolume K K (Fin.cons (axisSegment i r) D) * afVolume L L (Fin.cons (axisSegment i r) D) ≤
      afVolume K L (Fin.cons (axisSegment i r) D)^2 := by
  have hd : 0 < ((m+3 : ℕ) : ℝ)^2 := by positivity
  apply (mul_le_mul_iff_right₀ hd).mp
  have ht := mul_le_mul_of_nonneg_left h (sq_nonneg (r : ℝ))
  linear_combination (norm := (ring_nf; exact le_rfl)) ht +
    (((m+3 : ℕ) : ℝ) * afVolume L L (Fin.cons (axisSegment i r) D)) * afVolume_axisSegment_reference i r K K D +
    ((r : ℝ) * afVolume (project i K) (project i K) (project i ∘ D)) * afVolume_axisSegment_reference i r L L D -
    (((m+3 : ℕ) : ℝ) * afVolume K L (Fin.cons (axisSegment i r) D) +
      (r : ℝ) * afVolume (project i K) (project i L) (project i ∘ D)) * afVolume_axisSegment_reference i r K L D

/-- The three-dimensional AF inequality with an arbitrary coordinate segment
as its reference body, and arbitrary compact convex comparison bodies. -/
theorem alexandrov_fenchel_segment_three (i : Fin 3) (r : ℝ≥0) (K L : Body 3) :
    afVolume K K (fun _ : Fin 1 => axisSegment i r) * afVolume L L (fun _ : Fin 1 => axisSegment i r) ≤
      afVolume K L (fun _ : Fin 1 => axisSegment i r)^2 := by
  let D : Fin 0 → Body 3 := Fin.elim0
  have he : (fun _ : Fin 1 => axisSegment i r) = Fin.cons (axisSegment i r) D :=
    funext fun j => Fin.cases rfl (fun t => t.elim0) j
  rw [he]
  exact alexandrov_fenchel_axisSegment_reference i r K L D (Planar.alexandrov_fenchel ..)

end Extrusion
end AFEquality
