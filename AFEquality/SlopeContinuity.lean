/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.EnvelopeNullMass
import AFEquality.ChartFlats
import AFEquality.Approximation

/-! Stability of slopes in a family of convex functions used in the chart
mass formula. For a fixed tilt, minimizers in a compact set project to a
closed set of parameters. Almost every tilt has a unique minimizer on a
compact set. -/

noncomputable section
namespace AFEquality
open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace

variable {A : Type*} [TopologicalSpace A] {n : ℕ}

theorem closed_parameters_of_minimizer (f : A → Space n → ℝ)
    (hf : Continuous (Function.uncurry f)) {C : Set (Space n)} (hc : IsCompact C)
    (S : Set (Space n)) :
    IsClosed {a : A | ∃ x ∈ C, IsMinOn (f a) S x} := by
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let H := {z : A × C | IsMinOn (f z.1) S z.2.val}
  have he : H = ⋂ y ∈ S, {z : A × C | f z.1 z.2.val ≤ f z.1 y} := by
    ext z
    simp only [H,mem_setOf_eq,isMinOn_iff,mem_iInter]
  have hH : IsClosed H := by
    rw [he]
    exact isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_le
      (hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
      (hf.comp (continuous_fst.prodMk (continuous_const (y := y))))
  have im : Prod.fst '' H = {a : A | ∃ x ∈ C, IsMinOn (f a) S x} := by
    ext a
    constructor
    · rintro ⟨⟨a,x⟩,hm,rfl⟩
      exact ⟨x.val,x.property,hm⟩
    · rintro ⟨x,hx,hm⟩
      exact ⟨(a,⟨x,hx⟩),hm,rfl⟩
  rw [← im]
  exact isClosedMap_fst_of_compactSpace H hH

/-- Slopes over a fixed compact set cannot acquire a new limiting value
from a convergent family when the parameter varies and the slope is held fixed. -/
theorem isClosed_parameters_subgradientImage (F : A → Space n → ℝ) (hf : Continuous (Function.uncurry F))
    {C : Set (Space n)} (hc : IsCompact C) (p : Space n →L[ℝ] ℝ) :
    IsClosed {a : A | p ∈ subgradientImage univ C (F a)} := by
  let f (a : A) (z : Space n) := F a z-p z
  have cf : Continuous (Function.uncurry f) := hf.sub (p.continuous.comp continuous_snd)
  simpa only [subgradientImage,mem_setOf_eq,subgradOn_iff_min,f] using
    closed_parameters_of_minimizer f cf hc univ

/-- For almost every slope occurring in an open set with compact closure, every
sufficiently close parameter realizes the same slope somewhere in that set.
The compact set used to localize the minimizers need not be convex. -/
theorem ae_eventually_mem_subgradientImage (F : A → Space n → ℝ) (hF : Continuous (Function.uncurry F))
    (conv : ∀ a, ConvexOn ℝ univ (F a)) (a : A) {D : Set (Space n)}
    (hd : IsOpen D) (hk : IsCompact (closure D)) :
    ∀ᵐ p : Space n ∂volume, innerSL ℝ p ∈ subgradientImage univ D (F a) →
      ∀ᶠ b in 𝓝 a, innerSL ℝ p ∈ subgradientImage univ D (F b) := by
  by_cases hn : D.Nonempty
  · have cont (b : A) : Continuous (F b) := hF.comp (continuous_const.prodMk continuous_id)
    filter_upwards [ae_unique_tilted_minimizer hk hn.closure (cont a).continuousOn] with p unique
    rintro ⟨x,hx,hp⟩
    let f (b : A) (y : Space n) := F b y-innerSL ℝ p y
    have cf : Continuous (Function.uncurry f) := hF.sub ((innerSL ℝ p).continuous.comp continuous_snd)
    let B := closure D ∩ Dᶜ
    have hB : IsCompact B := hk.inter_right hd.isClosed_compl
    have mx : IsMinOn (f a) (closure D) x :=
      isMinOn_iff.mpr fun y _ => (subgradOn_iff_min ..).mp hp (mem_univ y)
    have safe : a ∈ {b : A | ∃ y ∈ B, IsMinOn (f b) (closure D) y}ᶜ := by
      rintro ⟨y,hy,hm⟩
      have e : y = x := unique.unique ⟨hy.1,hm⟩ ⟨subset_closure hx,mx⟩
      exact hy.2 (e.symm ▸ hx)
    filter_upwards [(closed_parameters_of_minimizer f cf hB (closure D)).isOpen_compl.mem_nhds safe] with b hb
    obtain ⟨y,hy,hm⟩ := hk.exists_isMinOn hn.closure
      ((cont b).sub (innerSL ℝ p).continuous).continuousOn
    have hyD : y ∈ D := by
      by_contra h
      exact hb ⟨y,⟨hy,h⟩,hm⟩
    have localmin := hm.isLocalMin (mem_of_superset (hd.mem_nhds hyD) subset_closure)
    exact ⟨y,hyD,(subgradOn_iff_min ..).mpr (IsMinOn.of_isLocalMinOn_of_convexOn (mem_univ y)
      (localmin.on univ) ((conv b).sub ((innerSL ℝ p).toLinearMap.concaveOn convex_univ)))⟩
  · rw [not_nonempty_iff_eq_empty.mp hn]
    simp [subgradientImage]

namespace Extrusion

/-- The support chart varies continuously with both the body in the Hausdorff
metric and its base point. -/
theorem continuous_joint_chartFunction (i : Fin (n+1)) :
    Continuous (Function.uncurry (chartFunction i)) := by
  let u := gnomonic i
  let v := chartVector i
  have cv : Continuous v := (insertZero i).continuous_of_finiteDimensional.sub continuous_const
  have hu (x : Space n) : ‖v x‖ • (u x).val = v x := by
    change ‖v x‖ • (‖v x‖⁻¹ • v x) = v x
    by_cases h : v x = 0
    · simp [h]
    · rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]
  have repr (z : Body (n+1) × Space n) :
      chartFunction i z.1 z.2 = ‖v z.2‖ * sphereSupport z.1 (u z.2) := by
    rw [show ‖v z.2‖ * sphereSupport z.1 (u z.2) = h z.1 (‖v z.2‖ • (u z.2).val) from
      (h_smul_normal _ _ (norm_nonneg _)).symm,hu]
    rfl
  apply Continuous.congr _ (fun z => (repr z).symm)
  exact (cv.norm.comp continuous_snd).mul (continuous_eval.comp
    (((lipschitz_sphereSupport _).continuous.comp continuous_fst).prodMk
      ((continuous_gnomonic i).comp continuous_snd)))

end Extrusion
end AFEquality
