/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthOffset
import AFEquality.GapLengthNearby

/-! Cartesian coordinates for the gap-length bound. The first coordinate s
runs along the fixed ruling. The other ruling through each point is
graphed over x, and a page plane through the s-axis is y = u*x. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric
open scoped Topology

def GapPartnerLine.point (L : GapPartnerLine) (x : ℝ) : Space 3 :=
  xyz (L.axis x) x (L.heightAt x)

def GapAxialLine.point (L : GapAxialLine) (u s : ℝ) : Space 3 :=
  xyz s (L.x s) (L.y u s)

/-- Reflecting the coordinate normal to the page changes the sign of
the plane parameter. The axial coordinate and x are fixed. -/
def GapPartnerLine.signed (L : GapPartnerLine) (σ : ℝ) : GapPartnerLine :=
  { L with heightIntercept := σ*L.heightIntercept, heightSlope := σ*L.heightSlope }

def GapAxialLine.signed (L : GapAxialLine) (σ : ℝ) : GapAxialLine :=
  { L with dy := σ*L.dy }

private theorem signed_y (L : GapAxialLine) (σ u s : ℝ) :
    (L.signed σ).y (σ*u) s = σ*L.y u s := by
  unfold GapAxialLine.signed GapAxialLine.y
  ring

private theorem signed_height (L : GapPartnerLine) (σ x : ℝ) :
    (L.signed σ).heightAt x = σ*L.heightAt x := by
  unfold GapPartnerLine.signed GapPartnerLine.heightAt
  ring

private theorem signed_window {M : Set GapPartnerLine} {h u μ σ : ℝ}
    (w : gapStripIncidence M h u μ) (nz : σ ≠ 0) :
    gapStripIncidence ((fun L : GapPartnerLine => L.signed σ) '' M) h (σ*u) μ := by
  rintro _ ⟨L,mem,rfl⟩ x hx inside eq
  rw [signed_height,mul_assoc] at eq
  exact congrArg (σ * ·) (w L mem x hx inside (mul_left_cancel₀ nz eq))

/-- The source of the neighboring axial lines at a non-start. Each line
passes through an extreme point on the positive partner ray, and the
partner lines converge at every extreme point of the base line by
continuity of the partner directions. The local affine germs are those
of the line alternative. -/
structure GapAxialApproach (F : Fin 3 → Space 3 → ℝ) (E N : Set (Space 3))
    (M : Set GapPartnerLine) (B : Space 3 → GapPartnerLine) (T : Set ℝ)
    (θ : ℝ → ℝ) (h t : ℝ) where
  line : ℕ → GapAxialLine
  convergeBase : Tendsto (fun n => (line n).t) atTop (𝓝 t)
  convergeOffset : Tendsto (fun n => (line n).p) atTop (𝓝 0)
  positive : ∀ n, 0 < (line n).p
  convergeDx : Tendsto (fun n => (line n).dx) atTop (𝓝 0)
  convergeDy : Tendsto (fun n => (line n).dy) atTop (𝓝 0)
  anchor : ∀ n, (line n).point (θ t) (line n).t ∈ E
  disjoint_axis : ∀ᶠ n in atTop, ∀ k ∈ Ioo (-h) h,
    (line n).y (θ t) k = 0 → (line n).x k ≠ 0
  disjoint_page : ∃ μ > 0, ∀ᶠ n in atTop, ∀ k ∈ Ioo (-h) h,
    (line n).y (θ t) k = 0 → (line n).x k ∉ Ioo 0 μ
  germs : ∀ᶠ n in atTop, ∀ k ∈ Ioo (-h) h, (line n).point (θ t) k ∉ E → ∀ i,
    ∃ a b : ℝ, (fun z => F i ((line n).point (θ t) z)) =ᶠ[𝓝 k] (fun z => a*z+b)

theorem gap_tendsto_xyz {a b c : ℕ → ℝ} {s x y : ℝ}
    (ha : Tendsto a atTop (𝓝 s)) (hb : Tendsto b atTop (𝓝 x)) (hc : Tendsto c atTop (𝓝 y)) :
    Tendsto (fun n => xyz (a n) (b n) (c n)) atTop (𝓝 (xyz s x y)) := by
  exact ((ha.smul_const _).add (hb.smul_const _)).add (hc.smul_const _)

theorem GapAxialApproach.tendsto_points {F E N M B T θ h t}
    (A : GapAxialApproach F E N M B T θ h t) {s : ℝ} {z : ℕ → ℝ}
    (lim : Tendsto z atTop (𝓝 s)) :
    Tendsto (fun n => (A.line n).point (θ t) (z n)) atTop (𝓝 (xyz s 0 0)) := by
  apply gap_tendsto_xyz lim
  · simpa [GapAxialLine.x] using A.convergeOffset.add ((lim.sub A.convergeBase).mul A.convergeDx)
  · simpa [GapAxialLine.y] using (A.convergeOffset.const_mul (θ t)).add
      ((lim.sub A.convergeBase).mul A.convergeDy)

theorem GapAxialApproach.avoids_ray {F E N M B T θ h t}
    (A : GapAxialApproach F E N M B T θ h t) :
    ∀ᶠ n in atTop, ∀ k ∈ Ioo (-h) h, (A.line n).y (θ t) k = 0 → (A.line n).x k < 0 := by
  obtain ⟨μ,pos,avoid⟩ := A.disjoint_page
  have bound (s : ℝ) : ∀ᶠ n in atTop, (A.line n).x s < μ := by
    have lim := A.convergeOffset.add ((tendsto_const_nhds (x := s)).sub A.convergeBase |>.mul A.convergeDx)
    have cv : Tendsto (fun n => (A.line n).x s) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_add,GapAxialLine.x] using lim
    exact cv.eventually_lt_const pos
  filter_upwards [A.disjoint_axis,avoid,bound (-h),bound h] with n axis noPage lo hi
  intro k hk zero
  have small : (A.line n).x k < μ := by
    by_cases sn : 0 ≤ (A.line n).dx
    · have le := mul_le_mul_of_nonneg_right (sub_le_sub_right hk.2.le (A.line n).t) sn
      dsimp only [GapAxialLine.x] at hi ⊢
      linarith
    · have le := mul_le_mul_of_nonpos_right (sub_le_sub_right hk.1.le (A.line n).t) (le_of_not_ge sn)
      dsimp only [GapAxialLine.x] at lo ⊢
      linarith
  exact lt_of_not_ge (fun nonneg => noPage k hk zero
    ⟨lt_of_le_of_ne nonneg (Ne.symm (axis k hk zero)),small⟩)

theorem GapAxialApproach.partner_hits {F E N M B T θ h t}
    (A : GapAxialApproach F E N M B T θ h t)
    (openN : IsOpen N) (cont : ∀ i, ContinuousOn (F i) N)
    (axisInside : ∀ s ∈ Ioo (-h) h, xyz s 0 0 ∈ N)
    (extreme : ∀ s ∈ T, xyz s 0 0 ∈ Extrusion.functionExtremePoints F)
    (family : ∀ p ∈ E, B p ∈ M ∧ (B p).axis (p 1) = p 0 ∧ (B p).heightAt (p 1) = p 2)
    (slopes : ∀ s ∈ T, ContinuousWithinAt (fun p => (B p).axisSlope) E (xyz s 0 0) ∧
      ContinuousWithinAt (fun p => (B p).heightSlope) E (xyz s 0 0) ∧
      (B (xyz s 0 0)).heightSlope = θ s)
    {s : ℝ} (sT : s ∈ T) (hs : s ∈ Ioo (-h) h) :
    Nonempty (GapAxialHits M A.line (θ t) s (θ s)) := by
  let r := min (s+h) (h-s)
  have rp : 0 < r := lt_min (by linarith [hs.1]) (sub_pos.mpr hs.2)
  have win (k : ℝ) (hk : k ∈ Ioo (-r) r) : s+k ∈ Ioo (-h) h := by
    constructor <;> linarith [hk.1,hk.2,min_le_left (s+h) (h-s),min_le_right (s+h) (h-s)]
  let ℓ (n : ℕ) (k : ℝ) := (A.line n).point (θ t) (s+k)
  let d := xyz 1 0 0
  have nz : d ≠ 0 := fun zero => by
    have := congrArg (fun p : Space 3 => p 0) zero
    simp [d] at this
  have path (k : ℝ) : xyz s 0 0+k • d = xyz (s+k) 0 0 := by
    dsimp [d,xyz]
    module
  have lim (k : ℝ) : Tendsto (fun n => ℓ n k) atTop (𝓝 (xyz s 0 0+k • d)) := by
    rw [path]
    exact A.tendsto_points tendsto_const_nhds
  have dense := nearby_flat_lines_meet_extreme (E := E) (extreme s sT) nz cont ℓ rp
    (fun k _ => lim k) (fun k hk => by
      have inn := axisInside _ (win k hk)
      refine ⟨path k ▸ inn,(lim k) (openN.mem_nhds (path k ▸ inn))⟩) (by
      filter_upwards [A.germs] with n germs
      intro k hk missing i
      obtain ⟨a,b,aff⟩ := germs (s+k) (win k hk) missing i
      have shift : Tendsto (fun y : ℝ => s+y) (𝓝 k) (𝓝 (s+k)) :=
        continuous_const.continuousAt.add continuousAt_id
      refine ⟨a,a*s+b,?_⟩
      filter_upwards [shift aff] with z hz
      change F i ((A.line n).point (θ t) (s+z)) = a*z+(a*s+b)
      rw [hz]
      ring)
  let S (n : ℕ) := {k : ℝ | ℓ n k ∈ E}
  have ne (n : ℕ) : (S n).Nonempty := by
    refine ⟨(A.line n).t-s,?_⟩
    simpa [S,ℓ] using A.anchor n
  obtain ⟨k,ok,cv⟩ := select_nearby_line_parameters ne (fun ε pos => by
    filter_upwards [dense ε pos] with n hit
    obtain ⟨z,small,mem⟩ := hit
    exact ⟨z,mem,small⟩)
  let p (n : ℕ) := ℓ n (k n)
  have atS : Tendsto (fun n => s+k n) atTop (𝓝 s) := by simpa using cv.const_add s
  have pLim := A.tendsto_points atS
  have restricted : Tendsto p atTop (𝓝[E] (xyz s 0 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨pLim,Eventually.of_forall ok⟩
  obtain ⟨one,two,eq⟩ := slopes s sT
  refine ⟨⟨fun n => s+k n,atS,fun n => B (p n),fun n => (family _ (ok n)).1,
    _,one.tendsto.comp restricted,eq ▸ two.tendsto.comp restricted,?_,?_⟩⟩
  · intro n
    simpa [p,ℓ,GapAxialLine.point] using (family _ (ok n)).2.1
  · intro n
    simpa [p,ℓ,GapAxialLine.point] using (family _ (ok n)).2.2


/-- The order inequality is invariant under reflection normal to the
initial page. Both orientations use the same incidences and hit points. -/
theorem GapAxialApproach.signed_order {F E N M B T θ h t}
    (A : GapAxialApproach F E N M B T θ h t)
    (hit : ∀ s ∈ T, Nonempty (GapAxialHits M A.line (θ t) s (θ s)))
    (inside : T ⊆ Ioo (-h) h) (ht : t ∈ T)
    {μ : ℝ} (pos : 0 < μ) (window : gapStripIncidence M h 0 μ)
    {σ : ℝ} (nz : σ ≠ 0) (up : 0 < σ*θ t)
    {w s : ℝ} (hw : w ∈ T) (hs : s ∈ T) (st : s < t) (tw : t < w)
    (right : σ*θ t < σ*θ w) : 0 ≤ σ*θ s ∧ σ*θ s ≤ σ*θ t := by
  let lines n := (A.line n).signed σ
  let M' := (fun L : GapPartnerLine => L.signed σ) '' M
  have hits (k) (hk : k ∈ T) : Nonempty (GapAxialHits M' lines (σ*θ t) k (σ*θ k)) := by
    let K := (hit k hk).some
    refine ⟨⟨K.atAxis,K.approach,fun n => (K.lines n).signed σ,
      fun n => mem_image_of_mem _ (K.member n),_,K.convergeAxisSlope,K.convergeSlope.const_mul σ,
      K.axis_eq,?_⟩⟩
    intro n
    rw [signed_height,show (lines n).y (σ*θ t) (K.atAxis n) =
      σ*(A.line n).y (θ t) (K.atAxis n) from signed_y ..]
    exact congrArg (σ * ·) (K.height_eq n)
  have avoid : ∀ᶠ n in atTop, ∀ k ∈ Ioo (-h) h, (lines n).y (σ*θ t) k = 0 →
      (lines n).x k < 0 := by
    filter_upwards [A.avoids_ray] with n cut
    intro k hk eq
    rw [show (lines n).y (σ*θ t) k = σ*(A.line n).y (θ t) k from signed_y ..] at eq
    exact cut k hk ((mul_eq_zero.mp eq).resolve_left nz)
  have win : gapStripIncidence M' h 0 μ := by
    simpa only [mul_zero] using signed_window window nz
  have dy : Tendsto (fun n => (lines n).dy) atTop (𝓝 0) := by
    simpa only [lines,GapAxialLine.signed,mul_zero] using A.convergeDy.const_mul σ
  exact page_order_of_axial_lines (M := M') (A := lines) (θ := fun k => σ*θ k) up pos win
    inside ht A.convergeBase A.convergeOffset A.positive A.convergeDx dy avoid hits hw hs st tw right

end AFEquality.Parabolic
