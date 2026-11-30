/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MixedVolume
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Convex.PathConnected

/-! The segment projection formula for mixed volume. -/

noncomputable section

namespace AFEquality
namespace Extrusion

open Set MeasureTheory
open scoped Pointwise NNReal

variable {n : ℕ}

private def fiber {X : Type*} (T : Set (ℝ × X)) (y : X) : Set ℝ :=
  (fun t => (t,y)) ⁻¹' T

private theorem interval_add {a b r : ℝ} (hab : a ≤ b) (hr : 0 ≤ r) :
    Icc a b + Icc 0 r = Icc a (b+r) := by
  ext t
  constructor
  · rintro ⟨x, ⟨hx,hx'⟩, z, ⟨hz,hz'⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨ht,ht'⟩
    by_cases h : t ≤ b
    · exact ⟨t,⟨ht,h⟩,0,⟨le_rfl,hr⟩,add_zero _⟩
    · exact ⟨b,⟨hab,le_rfl⟩,t-b,⟨by linarith,by linarith⟩,by ring⟩

private theorem fiber_add {X : Type*} [AddZeroClass X] (T : Set (ℝ × X)) (r : ℝ) (y : X) :
    fiber (T + Icc 0 r ×ˢ {0}) y = fiber T y + Icc 0 r := by
  ext t
  constructor
  · rintro ⟨⟨x,p⟩,hp,⟨z,q⟩,⟨hz,hq⟩,he⟩
    obtain rfl : q = 0 := hq
    obtain rfl : p = y := by simpa using congrArg Prod.snd he
    exact ⟨x,hp,z,hz,congrArg Prod.fst he⟩
  · rintro ⟨x,hx,z,hz,rfl⟩
    exact ⟨(x,y),hx,(z,0),⟨hz,rfl⟩,by simp⟩

/-- Extruding a compact convex set by a coordinate segment adds its projected volume
times the segment length. The formula also holds when the original set is flat. -/
theorem volume_extrude (T : Set (ℝ × (Fin n → ℝ))) (hc : IsCompact T) (hv : Convex ℝ T)
    {r : ℝ} (hr : 0 ≤ r) :
    volume (T + Icc 0 r ×ˢ {0}) = volume T + ENNReal.ofReal r * volume (Prod.snd '' T) := by
  classical
  let P := Prod.snd '' T
  have hP : MeasurableSet P := (hc.image continuous_snd).measurableSet
  have hT : MeasurableSet (T + Icc 0 r ×ˢ {0}) :=
    (hc.add (isCompact_Icc.prod isCompact_singleton)).measurableSet
  have per (y : Fin n → ℝ) :
      volume (fiber (T + Icc 0 r ×ˢ {0}) y) =
        volume (fiber T y) + P.indicator (fun _ => ENNReal.ofReal r) y := by
    rw [fiber_add]
    by_cases hy : y ∈ P
    · obtain ⟨⟨x,p⟩,hx,rfl⟩ := hy
      have hne : (fiber T p).Nonempty := ⟨x,hx⟩
      have hcompact : IsCompact (fiber T p) := by
        apply (hc.image continuous_fst).of_isClosed_subset
          (hc.isClosed.preimage (Continuous.prodMk_left p))
        exact fun t ht => ⟨(t,p),ht,rfl⟩
      have hconv : Convex ℝ (fiber T p) := by
        intro a ha b hb s t hs ht hst
        have hh := hv ha hb hs ht hst
        simpa [fiber, ← add_smul, hst] using hh
      have he := eq_Icc_of_connected_compact (hconv.isConnected hne) hcompact
      have hab := csInf_le_csSup hne hcompact.bddBelow hcompact.bddAbove
      have hp : p ∈ P := ⟨(x,p),hx,rfl⟩
      rw [indicator_of_mem hp, he, interval_add hab hr, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_add (sub_nonneg.mpr hab) hr]
      congr 1
      ring
    · have hempty : fiber T y = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => hy ⟨(x,y),hx,rfl⟩
      simp [hempty, hy]
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hT, Measure.prod_apply_symm hc.measurableSet]
  change (∫⁻ y, volume (fiber (T + Icc 0 r ×ˢ {0}) y)) = _
  simp_rw [per]
  have hm : Measurable (fun y => volume (fiber T y)) := measurable_measure_prodMk_right hc.measurableSet
  rw [lintegral_add_left hm,
    lintegral_indicator hP, setLIntegral_const]
  simp [P, fiber]

private def split (i : Fin (n+1)) : Space (n+1) →ₗ[ℝ] ℝ × (Fin n → ℝ) where
  toFun x := (x i, fun j => x (i.succAbove j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def splitEquiv (i : Fin (n+1)) : Space (n+1) ≃ᵐ ℝ × (Fin n → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin (n+1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i)

private theorem split_volume (i : Fin (n+1)) (T : Set (Space (n+1))) :
    volume (split i '' T) = volume T := by
  have hp : MeasurePreserving (splitEquiv i) volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).comp
      (PiLp.volume_preserving_ofLp (Fin (n+1)))
  change volume (splitEquiv i '' T) = _
  rw [MeasurableEquiv.image_eq_preimage_symm]
  exact hp.symm.measure_preimage_equiv T

private def axis (i : Fin (n+1)) : ℝ →ₗ[ℝ] Space (n+1) :=
  LinearMap.toSpanSingleton ℝ _ (PiLp.single 2 i (1 : ℝ))

private theorem split_axis (i : Fin (n+1)) (t : ℝ) : split i (axis i t) = (t,0) := by
  apply Prod.ext
  · simp [split, axis]
  · funext j
    simp [split, axis, Fin.succAbove_ne]

/-- The segment from zero to the specified nonnegative length along coordinate i. -/
def axisSegment (i : Fin (n+1)) (r : ℝ≥0) : Body (n+1) :=
  ⟨axis i '' Icc 0 (r:ℝ), (convex_Icc _ _).linear_image _,
    isCompact_Icc.image (axis i).continuous_of_finiteDimensional,
    (nonempty_Icc.mpr r.2).image _⟩

def dropCoordinate (i : Fin (n+1)) : Space (n+1) →ₗ[ℝ] Space n where
  toFun x := WithLp.toLp 2 (fun j => x (i.succAbove j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Orthogonal projection along coordinate i, expressed in the other coordinates. -/
def project (i : Fin (n+1)) (K : Body (n+1)) : Body n :=
  ⟨dropCoordinate i '' (K : Set _), K.convex.linear_image _,
    K.isCompact.image (dropCoordinate i).continuous_of_finiteDimensional, K.nonempty.image _⟩

theorem project_add (i : Fin (n+1)) (K L : Body (n+1)) :
    project i (K+L) = project i K + project i L :=
  SetLike.coe_injective (Set.image_add (dropCoordinate i))

@[simp] theorem project_zero (i : Fin (n+1)) : project i 0 = 0 := by
  apply SetLike.coe_injective
  change dropCoordinate i '' {0} = {0}
  simp

theorem bodyVolume_add_axisSegment (K : Body (n+1)) (i : Fin (n+1)) (r : ℝ≥0) :
    bodyVolume (K + axisSegment i r) = bodyVolume K + r * bodyVolume (project i K) := by
  let T := split i '' (K : Set _)
  have hseg : split i '' (axisSegment i r : Set (Space (n+1))) = Icc 0 (r:ℝ) ×ˢ {0} := by
    change split i '' (axis i '' Icc 0 (r:ℝ)) = _
    rw [image_image]
    simp only [split_axis]
    exact prod_singleton.symm
  have hproj : volume (Prod.snd '' T) = volume (project i K : Set (Space n)) := by
    let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
    have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin n)
    have hp : (project i K : Set (Space n)) = e '' (Prod.snd '' T) := by
      dsimp only [T]
      rw [image_image, image_image]
      rfl
    rw [hp, e.image_eq_preimage_symm, he.symm.measure_preimage_equiv]
  have eq := volume_extrude T (K.isCompact.image (split i).continuous_of_finiteDimensional)
    (K.convex.linear_image (split i)) r.2
  rw [hproj] at eq
  dsimp only [T] at eq
  rw [split_volume] at eq
  have big : volume ((K + axisSegment i r : Body (n+1)) : Set (Space (n+1))) =
      volume (K : Set (Space (n+1))) + ENNReal.ofReal r * volume (project i K : Set (Space n)) := by
    rw [← split_volume i, ConvexBody.coe_add, Set.image_add, hseg]
    exact eq
  have realEq := congrArg ENNReal.toReal big
  rw [ENNReal.toReal_add K.isCompact.measure_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (project i K).isCompact.measure_ne_top),
    ENNReal.toReal_mul] at realEq
  simpa [bodyVolume, measureReal_def] using realEq

private theorem differences_axis (Ks : List (Body (n+1))) (K : Body (n+1))
    (i : Fin (n+1)) (r : ℝ≥0) :
    volumeDifferences (Ks ++ [axisSegment i r]) K =
      (r:ℝ) * volumeDifferences (Ks.map (project i)) (project i K) := by
  induction Ks generalizing K with
  | nil =>
    change bodyVolume (K + axisSegment i r) - bodyVolume K = _
    rw [bodyVolume_add_axisSegment]
    change bodyVolume K + (r:ℝ) * bodyVolume (project i K) - bodyVolume K =
      (r:ℝ) * bodyVolume (project i K)
    ring
  | cons a as ih =>
    change volumeDifferences (as ++ [axisSegment i r]) (K+a) -
      volumeDifferences (as ++ [axisSegment i r]) K =
      (r:ℝ) * (volumeDifferences (as.map (project i)) (project i K + project i a) -
        volumeDifferences (as.map (project i)) (project i K))
    rw [ih, ih, project_add, mul_sub]

/-- Projection formula with its dimension factor for a segment and arbitrary remaining bodies. -/
theorem mixedVolume_axisSegment (i : Fin (n+1)) (r : ℝ≥0) (Ks : Fin n → Body (n+1)) :
    ((n+1 : ℕ) : ℝ) * mixedVolume (Fin.cons (axisSegment i r) Ks) =
      (r:ℝ) * mixedVolume (project i ∘ Ks) := by
  unfold mixedVolume
  rw [List.ofFn_cons, volumeDifferences_perm (List.perm_append_singleton _ _).symm, differences_axis, project_zero,
    List.map_ofFn, Nat.factorial_succ, Nat.cast_mul]
  field_simp

end Extrusion
end AFEquality
