/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapStripChords

/-! Base-point selection, propagation of the chosen side of the ruled
quadric along the flat lines, and the transverse width of the
odd segment used for the strip families. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric
open scoped Topology

/-- Closure supplies a sequence of extreme points lying on a single
side of the ruled graph, inside any prescribed open neighborhood. -/
theorem one_sided_sequence_of_closure {E U : Set (Space 3)} {b : Space 3}
    (op : IsOpen U) (inside : b ∈ U) (hit : b ∈ closure (E \ {x | height x=0})) :
    ∃ (σ : ℝ) (Y : ℕ → Space 3), (σ=1 ∨ σ= -1) ∧ Tendsto Y atTop (𝓝 b) ∧
      ∀ n, Y n ∈ E ∩ U ∧ 0<σ*height (Y n) := by
  obtain ⟨X,inE,cv⟩ := mem_closure_iff_seq_limit.mp hit
  have seen : ∀ᶠ n in atTop, (X n ∈ U ∧ 0<height (X n)) ∨ (X n ∈ U ∧ height (X n)<0) := by
    filter_upwards [cv (op.mem_nhds inside)] with n hn
    rcases lt_or_gt_of_ne (show height (X n)≠0 from (inE n).2) with neg|pos
    · exact Or.inr ⟨hn,neg⟩
    · exact Or.inl ⟨hn,pos⟩
  rcases frequently_or_distrib.mp seen.frequently with hp|hn
  · obtain ⟨k,mk,hk⟩ := extraction_of_frequently_atTop hp
    exact ⟨1,X ∘ k,Or.inl rfl,cv.comp mk.tendsto_atTop,fun n => ⟨⟨(inE _).1,(hk n).1⟩,by simpa using (hk n).2⟩⟩
  · obtain ⟨k,mk,hk⟩ := extraction_of_frequently_atTop hn
    exact ⟨-1,X ∘ k,Or.inr rfl,cv.comp mk.tendsto_atTop,fun n => ⟨⟨(inE _).1,(hk n).1⟩,by simpa using (hk n).2⟩⟩

/-- A whole affine chord through an off-piece point stays on its chosen
side in the ball. A first zero would force the entire line to be a ruling
of the piece. -/
theorem same_side_of_affine_chord {R σ : ℝ} {F : Space 3 → ℝ} (cont : ContinuousOn F (ball 0 R))
    (i : Fin 3) (flat : ∀ x ∈ ball (0 : Space 3) R, height x=0 → ∀ d ∈ flatDirectionsOn (ball 0 R) F x, graphRulingDirection i x d)
    {x : Space 3} (inside : x ∈ ball (0 : Space 3) R) (side : 0<σ*height x) (v : Sphere 3)
    (aff : ∃ a b : ℝ, ∀ t, x+t • v.val ∈ ball 0 R → F (x+t • v.val)=a*t+b) :
    ∀ t : ℝ, x+t • v.val ∈ ball 0 R → 0<σ*height (x+t • v.val) := by
  let U := {s : ℝ | x+s • v.val ∈ ball 0 R}
  have convex : Convex ℝ U := by
    intro r hr s hs a b ha hb sum
    have e : x+(a*r+b*s) • v.val=a • (x+r • v.val)+b • (x+s • v.val) := by
      rw [smul_add,smul_add,smul_smul,smul_smul,add_smul]
      calc x+((a*r) • v.val+(b*s) • v.val) = (a+b) • x+(a*r) • v.val+(b*s) • v.val := by rw [sum,one_smul]; abel
           _ = _ := by rw [add_smul]; abel
    change x+(a*r+b*s) • v.val ∈ ball 0 R
    exact e.symm ▸ (convex_ball (0 : Space 3) R) hr hs ha hb sum
  let h := fun s : ℝ => σ*height (x+s • v.val)
  have ch : Continuous h := by unfold h height; fun_prop
  have atZero : (0:ℝ) ∈ U := by simpa [U] using inside
  have nz (s : ℝ) (sin : s ∈ U) : h s≠0 := by
    intro zero
    have level := (mul_eq_zero.mp zero).resolve_left ((mul_pos_iff.mp side).elim (fun H => H.1.ne') (fun H => H.1.ne))
    obtain ⟨A,B,chord⟩ := aff
    have shift (u : ℝ) : x+s • v.val+u • v.val=x+(s+u) • v.val := by rw [add_smul]; abel
    have line : ∃ a b : ℝ, ∀ u, x+s • v.val+u • v.val ∈ ball 0 R →
        F (x+s • v.val+u • v.val)=a*u+b := by
      refine ⟨A,A*s+B,fun u inside => ?_⟩
      rw [shift] at inside ⊢
      rw [chord _ inside]
      ring
    have gone := (affine_line_through_piece isOpen_ball cont sin level i (flat _ sin level) v line).2 (-s)
    rw [shift,add_neg_cancel,zero_smul,add_zero] at gone
    rw [gone,mul_zero] at side
    exact side.false
  intro t tin
  by_contra! wrong
  have ends : (0:ℝ) ∈ Icc (h t) (h 0) := ⟨wrong,by simpa [h] using side.le⟩
  obtain ⟨s,si,z⟩ := convex.isPreconnected.intermediate_value tin atZero ch.continuousOn ends
  exact nz s si z

/-- The second coordinate of the transverse line fills an interval of
fixed width, uniformly for the converging sequence of oriented directions. -/
theorem transverse_line_covers_interval {t d δ : ℝ} (width : 0<δ) (slope : 0<d)
    {W : ℕ → Space 3} {D : ℕ → Sphere 3} (centers : Tendsto (fun n => W n 1) atTop (𝓝 t))
    (directions : Tendsto (fun n => (D n).val 1) atTop (𝓝 d)) :
    ∀ᶠ n in atTop, Icc (t-δ*d/2) (t+δ*d/2) ⊆ (fun s : ℝ => (W n+s • (D n).val) 1) '' Ioo (-δ) δ := by
  have left := centers.sub (directions.const_mul δ)
  have right := centers.add (directions.const_mul δ)
  have size := mul_pos width slope
  filter_upwards [left.eventually_lt_const (show t-δ*d<t-δ*d/2 by linarith),
    right.eventually_const_lt (show t+δ*d/2<t+δ*d by linarith),directions.eventually_const_lt slope] with n lo hi pos
  intro s hs
  change W n 1-δ*(D n).val 1<t-δ*d/2 at lo
  change t+δ*d/2<W n 1+δ*(D n).val 1 at hi
  refine ⟨(s-W n 1)/(D n).val 1,⟨(lt_div_iff₀ pos).mpr (by linarith [hs.1]),(div_lt_iff₀ pos).mpr (by linarith [hs.2])⟩,?_⟩
  change W n 1+((s-W n 1)/(D n).val 1)*(D n).val 1=s
  rw [div_mul_cancel₀ _ pos.ne']
  ring

end AFEquality.Parabolic
