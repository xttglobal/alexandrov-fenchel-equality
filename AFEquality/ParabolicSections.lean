/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ContactEnds

/-! Cutting a segment at the two fixed horizontal coordinate levels of
the envelope crossing theorem. The cuts depend continuously on its
endpoints while the difference of their second coordinates is
nonzero. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter
open scoped Topology

def sectionPoint (h : ℝ) (a b : Space 3) :=
  chord ((h-a 1)/(b 1-a 1)) a b

theorem sectionPoint_coordinate (h : ℝ) {a b : Space 3} (hn : b 1 ≠ a 1) :
    sectionPoint h a b 1 = h := by
  simp only [sectionPoint,chord,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  field_simp [sub_ne_zero.mpr hn]
  ring

theorem sectionPoint_mem {Z : Set (Space 3)} (cv : Convex ℝ Z)
    {a b : Space 3} (ha : a ∈ Z) (hb : b ∈ Z) {h : ℝ} (hl : a 1 ≤ h) (hr : h ≤ b 1)
    (hab : a 1 < b 1) : sectionPoint h a b ∈ Z := by
  have ht : (h-a 1)/(b 1-a 1) ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hl)
    (sub_nonneg.mpr hab.le),(div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hr _)⟩
  exact cv ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

theorem interpolate_sections {L : ℝ} (hL : 0 < L) {a b y : Space 3} (hab : a 1 < b 1)
    (hy : y ∈ segment ℝ a b) :
    chord ((y 1 + L)/(2*L)) (sectionPoint (-L) a b) (sectionPoint L a b) = y := by
  obtain ⟨t,_,rfl⟩ := (segment_eq_image ℝ a b) ▸ hy
  ext j
  simp only [sectionPoint,chord,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  field_simp [hL.ne',(sub_pos.mpr hab).ne']
  ring

theorem sectionPoint_tendsto {A B : ℕ → Space 3} {a b : Space 3}
    (hA : Tendsto A atTop (𝓝 a)) (hB : Tendsto B atTop (𝓝 b)) (hn : b 1 ≠ a 1) (h : ℝ) :
    Tendsto (fun t => sectionPoint h (A t) (B t)) atTop (𝓝 (sectionPoint h a b)) := by
  have ca := ((PiLp.continuous_apply 2 _ 1).tendsto a).comp hA
  have cb := ((PiLp.continuous_apply 2 _ 1).tendsto b).comp hB
  have ratio := ((tendsto_const_nhds (x := h)).sub ca).div (cb.sub ca) (sub_ne_zero.mpr hn)
  exact ((tendsto_const_nhds.sub ratio).smul hA).add (ratio.smul hB)

theorem section_height_limit {L : ℝ} (hL : 0 < L) {A B : ℕ → Space 3}
    (hA : Tendsto A atTop (𝓝 (EuclideanSpace.single (1 : Fin 3) (-2*L))))
    (hB : Tendsto B atTop (𝓝 (EuclideanSpace.single (1 : Fin 3) (2*L)))) (h : ℝ) :
    Tendsto (fun t => |height (sectionPoint h (A t) (B t))|) atTop (𝓝 0) := by
  have sep : (EuclideanSpace.single (1 : Fin 3) (2*L)) 1 ≠
      (EuclideanSpace.single (1 : Fin 3) (-2*L)) 1 := by simp; linarith
  have cont : Continuous (fun x : Space 3 => |height x|) := by unfold height; fun_prop
  have lim := (cont.tendsto _).comp (sectionPoint_tendsto hA hB sep h)
  simpa [Function.comp_def,sectionPoint,chord,height,PiLp.add_apply,PiLp.smul_apply,
    EuclideanSpace.single_apply] using lim

end AFEquality.Parabolic
