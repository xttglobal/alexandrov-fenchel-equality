/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ParabolicTilt
import AFEquality.ParabolicCrossing
import AFEquality.LocalFlatDirections

/-! Narrowness of contact sets at a doubly ruled piece.
The flat condition is used only at a graph point lying strictly between
two contacts. The bound also applies to a contact on the graph itself. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter
open scoped Topology

variable {Ω N : Set (Space 3)} {φ : Space 3 → ℝ}

/-- On the piece every symmetric affine germ on a double ruling is
horizontal in the second coordinate. Only arbitrarily short segments
around the graph point are tested. -/
def doubleRulingFlats (N : Set (Space 3)) (φ : Space 3 → ℝ) : Prop :=
  ∀ z ∈ N, height z = 0 → ∀ d : Space 3,
    (∀ᶠ t : ℝ in 𝓝 0, φ (z+t • d)+φ (z-t • d)=2*φ z) → d 1 = 0

/-- The ordinary, domain-sensitive flat restriction
supplies the germ condition for every open piece. -/
theorem doubleRulingFlats_of_local_flatDirections (op : IsOpen N)
    (flat : ∀ z ∈ N, height z = 0 → ∀ v ∈ flatDirectionsOn N φ z, v 1 = 0) :
    doubleRulingFlats N φ := by
  intro z zn level v germ
  have within (f : ℝ → Space 3) (c : Continuous f) (at₀ : f 0=z) : ∀ᶠ t in 𝓝 (0:ℝ), f t ∈ N :=
    (c.tendsto 0) (at₀ ▸ op.mem_nhds zn)
  have plus := within (fun t => z+t • v) (by fun_prop) (by simp)
  have minus := within (fun t => z-t • v) (by fun_prop) (by simp)
  obtain ⟨t,ok,positive⟩ := (((germ.and (plus.and minus)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t)).exists
  exact flat z zn level v ⟨t,positive,ok.2.1,ok.2.2,ok.1⟩

theorem second_eq_at_graph_contact (hf : ConvexOn ℝ Ω φ)
    (flat : doubleRulingFlats N φ) {p : Space 3 →L[ℝ] ℝ} {y w : Space 3}
    (hy : y ∈ contactSet Ω φ p) (hw : w ∈ contactSet Ω φ p)
    {s : ℝ} (hs : s ∈ Ioo 0 1) (inside : chord s y w ∈ N)
    (zero : height (chord s y w) = 0) : y 1 = w 1 := by
  let x := chord s y w
  let d := w-y
  have along {u : ℝ} (hu : u ∈ Ioo 0 1) : chord u y w ∈ contactSet Ω φ p :=
    convex_contactSet hf p hy hw (sub_nonneg.mpr hu.2.le) hu.1.le (by ring)
  have shift (u : ℝ) : chord (s+u) y w = x+u • d := by dsimp [x,d,chord]; module
  have forward : ∀ᶠ t : ℝ in 𝓝 0, s+t ∈ Ioo (0:ℝ) 1 :=
    (show Continuous (fun t : ℝ => s+t) by fun_prop).continuousAt.tendsto (x := 0) (by simpa using isOpen_Ioo.mem_nhds hs)
  have backward : ∀ᶠ t : ℝ in 𝓝 0, s+ -t ∈ Ioo (0:ℝ) 1 :=
    (show Continuous (fun t : ℝ => s+ -t) by fun_prop).continuousAt.tendsto (x := 0) (by simpa using isOpen_Ioo.mem_nhds hs)
  have f := flat x inside zero d (by
    filter_upwards [forward,backward] with t ht ht'
    have a := contact_intercept (along ht) (along hs)
    have b := contact_intercept (along ht') (along hs)
    rw [shift] at a
    rw [shift,neg_smul,← sub_eq_add_neg] at b
    change φ (x+t • d)-p (x+t • d) = φ x-p x at a
    change φ (x-t • d)-p (x-t • d) = φ x-p x at b
    simp only [map_add,map_sub,map_smul,smul_eq_mul] at a b
    linarith)
  exact (sub_eq_zero.mp f).symm

/-- A convex set containing the two endpoint contacts contains the closed ruling. -/
theorem grid_segment_mem {Z : Set (Space 3)} (cv : Convex ℝ Z) {A t : ℝ} (hA : 0 < A)
    (left : gridPoint (-A) t ∈ Z) (right : gridPoint A t ∈ Z)
    {c : ℝ} (hc : c ∈ Icc (-A) A) : gridPoint c t ∈ Z := by
  let s := (c+A)/(2*A)
  have hs : 0 ≤ s := div_nonneg (by linarith [hc.1]) (by positivity)
  have ht : s ≤ 1 := (div_le_one (by positivity : 0 < 2*A)).mpr (by linarith [hc.2])
  have eq : (1-s) • gridPoint (-A) t+s • gridPoint A t = gridPoint c t := by
    ext j
    fin_cases j <;> simp [s,gridPoint,PiLp.add_apply,PiLp.smul_apply] <;> field_simp <;> ring
  exact eq ▸ cv left right (sub_nonneg.mpr ht) hs (by ring)

/-- The exact loss in available width is the horizontal
distance from the center. No sign assumption on the contact height is needed. -/
theorem double_ruling_contact_narrow (hf : ConvexOn ℝ Ω φ) (cv : Convex ℝ N)
    (flat : doubleRulingFlats N φ) {A r t : ℝ} (width : r < A)
    {p : Space 3 →L[ℝ] ℝ} (ruled : ∀ c ∈ Icc (-A) A, gridPoint c t ∈ contactSet Ω φ p ∩ N)
    {y : Space 3} (hy : y ∈ contactSet Ω φ p ∩ N) (horizontal : |y 0| ≤ r) :
    |y 1-t| ≤ |height y|/(A-r) := by
  apply (le_div_iff₀ (sub_pos.mpr width)).mpr
  by_contra! wide
  let D := (A-r)*|t-y 1|
  have large : |height y| < D := by simpa only [D,abs_sub_comm t (y 1),mul_comm] using wide
  have posD : 0 < D := (abs_nonneg _).trans_lt large
  have diff : t-y 1 ≠ 0 := by
    intro e
    simp [D,e] at posD
  obtain ⟨s,hs₀,hs₁⟩ := exists_between ((div_lt_one posD).mpr large)
  have pos : 0 < s := (div_nonneg (abs_nonneg _) posD.le).trans_lt hs₀
  have scale : |height y| < s*D := (div_lt_iff₀ posD).mp hs₀
  let c := y 0 - height y/(s*(t-y 1))
  have spread : |height y/(s*(t-y 1))| < A-r := by
    rw [abs_div,abs_mul,abs_of_pos pos]
    exact (div_lt_iff₀ (mul_pos pos (abs_pos.mpr diff))).mpr (by
      calc |height y| < s*D := scale
           _ = _ := by dsimp [D]; ring)
  have window : c ∈ Icc (-A) A := abs_le.mp (show |c| ≤ A from
    (abs_sub (y 0) (height y/(s*(t-y 1)))).trans (by linarith))
  obtain ⟨contact,near⟩ := ruled c window
  have onGraph : height (chord s y (gridPoint c t)) = 0 := by
    rw [height_chord]
    simp only [height,gridPoint,xyz_first,xyz_second,xyz_third,sub_self,mul_zero,add_zero]
    change (1-s)*(y 2-y 0*y 1) + s*(1-s)*(c-y 0)*(t-y 1) = 0
    dsimp [c,height]
    field_simp [pos.ne',diff]
    ring
  have fix := second_eq_at_graph_contact hf flat hy.1 contact ⟨pos,hs₁⟩
    (cv hy.2 near (sub_nonneg.mpr hs₁.le) pos.le (by ring)) onGraph
  simp only [gridPoint,xyz_second] at fix
  exact diff (sub_eq_zero.mpr fix.symm)

end AFEquality.Parabolic
