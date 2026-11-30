/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthCrossing

/-! The plane-order argument in Cartesian coordinates.
The two components of the transverse offset of a line are affine in
the axial coordinate. Their determinant with the direction at the
base changes sign only at the base. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric
open scoped Topology

/-- An axial line through (t,p,u*p), graphed over its axial coordinate. -/
structure GapAxialLine where
  t : ℝ
  p : ℝ
  dx : ℝ
  dy : ℝ

def GapAxialLine.x (L : GapAxialLine) (s : ℝ) := L.p+(s-L.t)*L.dx
def GapAxialLine.y (L : GapAxialLine) (u s : ℝ) := u*L.p+(s-L.t)*L.dy

private theorem GapAxialLine.det_identity (L : GapAxialLine) (u s : ℝ) :
    L.y u s-u*L.x s = (s-L.t)*(L.dy-u*L.dx) := by
  unfold GapAxialLine.x GapAxialLine.y
  ring

/-- On the side where the determinant is nonpositive, the line stays
in the positive quadrant. Otherwise its chord back to (p,u*p)
crosses the closed positive x-axis. -/
theorem GapAxialLine.positive_quadrant {L : GapAxialLine} {h u s : ℝ}
    (p : 0 < L.p) (up : 0 < u) (center : L.t ∈ Ioo (-h) h) (hs : s ∈ Ioo (-h) h)
    (avoid : ∀ c ∈ Ioo (-h) h, L.y u c = 0 → L.x c < 0)
    (det : (s-L.t)*(L.dy-u*L.dx) ≤ 0) : 0 < L.x s ∧ 0 < L.y u s := by
  have y₀ : 0 < u*L.p := mul_pos up p
  have yPos : 0 < L.y u s := by
    by_contra! yNonpos
    let a := (u*L.p)/(u*L.p-L.y u s)
    have den : 0 < u*L.p-L.y u s := by linarith
    have apos : 0 < a := div_pos y₀ den
    have a1 : a ≤ 1 := (div_le_one den).mpr (by linarith)
    let c := L.t + a*(s-L.t)
    have cBlend : c = (1-a)*L.t+a*s := by dsimp [c]; ring
    have cinc : c ∈ Ioo (-h) h := by
      rw [cBlend]
      exact (convex_Ioo (-h) h) center hs (sub_nonneg.mpr a1) apos.le (by ring)
    have zero : L.y u c = 0 := by
      have id : L.y u c = (1-a)*(u*L.p)+a*L.y u s := by
        unfold GapAxialLine.y
        dsimp only [c]
        ring
      rw [id]
      dsimp only [a]
      field_simp [den.ne']
      ring
    have xc := avoid c cinc zero
    have negDet : (c-L.t)*(L.dy-u*L.dx) ≤ 0 := by
      dsimp only [c]
      rw [add_sub_cancel_left,mul_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos apos.le det
    rw [← L.det_identity,zero] at negDet
    linarith [mul_neg_of_pos_of_neg up xc]
  have bound := L.det_identity u s
  have xPos : 0 < L.x s := by
    by_contra! xn
    linarith [mul_nonpos_of_nonneg_of_nonpos up.le xn]
  exact ⟨xPos,yPos⟩

/-- The plane-order argument for one approximating axial line. Both
partner crossings are evaluated at their intersections with the plane
y=0. -/
theorem GapAxialLine.trap {L : GapAxialLine} {h u s w c d : ℝ}
    (p : 0 < L.p) (up : 0 < u) (center : L.t ∈ Ioo (-h) h)
    (hs : s ∈ Ioo (-h) h) (hw : w ∈ Ioo (-h) h) (st : s < L.t) (tw : L.t < w)
    (avoid : ∀ k ∈ Ioo (-h) h, L.y u k = 0 → L.x k < 0)
    (right : u < d) (hitR : L.x w-L.y u w/d ≤ 0)
    (hitL : L.x s-L.y u s/c ≤ 0) : 0 < c ∧ c ≤ u := by
  have slope : 0 < L.dy-u*L.dx := by
    by_contra! nonpos
    have det := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr tw.le) nonpos
    obtain ⟨xp,_⟩ := L.positive_quadrant p up center hw avoid det
    have bound := L.det_identity u w
    have k := (le_div_iff₀ (up.trans right)).mp (show L.x w ≤ L.y u w/d by linarith)
    nlinarith only [k,det,bound,mul_pos (sub_pos.mpr right) xp]
  have det := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr st.le) slope.le
  obtain ⟨xp,yp⟩ := L.positive_quadrant p up center hs avoid det
  have pos : 0 < c := by
    by_contra! cnpos
    have neg := div_nonpos_of_nonneg_of_nonpos yp.le cnpos
    linarith
  have k := (le_div_iff₀ pos).mp (show L.x s ≤ L.y u s/c by linarith)
  refine ⟨pos,le_of_not_gt ?_⟩
  intro greater
  nlinarith only [L.det_identity u s,det,k,mul_pos (sub_pos.mpr greater) xp]

/-- The partner lines of extreme points approaching axial coordinate
s, expressed by the equalities of their meeting points. -/
structure GapAxialHits (M : Set GapPartnerLine) (A : ℕ → GapAxialLine) (u s v : ℝ) where
  atAxis : ℕ → ℝ
  approach : Tendsto atAxis atTop (𝓝 s)
  lines : ℕ → GapPartnerLine
  member : ∀ n, lines n ∈ M
  axisSlope : ℝ
  convergeAxisSlope : Tendsto (fun n => (lines n).axisSlope) atTop (𝓝 axisSlope)
  convergeSlope : Tendsto (fun n => (lines n).heightSlope) atTop (𝓝 v)
  axis_eq : ∀ n, (lines n).axis ((A n).x (atAxis n)) = atAxis n
  height_eq : ∀ n, (lines n).heightAt ((A n).x (atAxis n)) = (A n).y u (atAxis n)

/-- The same-kind strip incidence gives the sign of the intersection
with the initial plane, including convergence of its axial coordinate. -/
theorem GapAxialHits.crossing_nonpos {M : Set GapPartnerLine} {A : ℕ → GapAxialLine}
    {h μ t u s v : ℝ} (K : GapAxialHits M A u s v)
    (base : Tendsto (fun n => (A n).t) atTop (𝓝 t))
    (offset : Tendsto (fun n => (A n).p) atTop (𝓝 0))
    (dx : Tendsto (fun n => (A n).dx) atTop (𝓝 0))
    (dy : Tendsto (fun n => (A n).dy) atTop (𝓝 0))
    (inside : s ∈ Ioo (-h) h) (pos : 0 < μ) (window : gapStripIncidence M h 0 μ)
    (nz : v ≠ 0) :
    ∀ᶠ n in atTop, (A n).x (K.atAxis n) -
      (A n).y u (K.atAxis n)/(K.lines n).heightSlope ≤ 0 := by
  let x (n : ℕ) := (A n).x (K.atAxis n)
  let y (n : ℕ) := (A n).y u (K.atAxis n)
  let X (n : ℕ) := x n-y n/(K.lines n).heightSlope
  have lx : Tendsto x atTop (𝓝 0) := by
    simpa [x,GapAxialLine.x] using offset.add ((K.approach.sub base).mul dx)
  have ly : Tendsto y atTop (𝓝 0) := by
    simpa [y,GapAxialLine.y] using (offset.const_mul u).add ((K.approach.sub base).mul dy)
  have lim : Tendsto X atTop (𝓝 0) := by
    simpa [X] using lx.sub (ly.div K.convergeSlope nz)
  have ax : Tendsto (fun n => (K.lines n).axis (X n)) atTop (𝓝 s) := by
    have orig := K.approach.add ((lim.sub lx).mul K.convergeAxisSlope)
    simp only [sub_zero,zero_mul,add_zero] at orig
    apply orig.congr
    intro n
    have eq := K.axis_eq n
    change (K.lines n).axisIntercept + x n*(K.lines n).axisSlope = K.atAxis n at eq
    unfold GapPartnerLine.axis
    linear_combination -eq
  filter_upwards [K.convergeSlope.eventually_ne nz,lim.eventually_lt_const pos,
    ax (isOpen_Ioo.mem_nhds inside)] with n different small ins
  apply le_of_not_gt
  intro positive
  have hit : (K.lines n).heightAt (X n) = 0*X n := by
    have eq := K.height_eq n
    dsimp only [GapPartnerLine.heightAt,X,x,y] at eq ⊢
    rw [zero_mul,sub_mul,div_mul_cancel₀ _ different]
    linarith only [eq]
  exact different (window _ (K.member n) _ ⟨positive,small⟩ ins hit)

/-- The plane-order argument for the orientation in which the plane at t
has positive slope. A larger slope to its right bounds every slope to
its left. -/
theorem page_order_of_axial_lines {M : Set GapPartnerLine} {T : Set ℝ} {θ : ℝ → ℝ}
    {A : ℕ → GapAxialLine} {t h μ : ℝ} (up : 0 < θ t) (pos : 0 < μ)
    (window : gapStripIncidence M h 0 μ)
    (inside : T ⊆ Ioo (-h) h) (ht : t ∈ T)
    (base : Tendsto (fun n => (A n).t) atTop (𝓝 t))
    (offset : Tendsto (fun n => (A n).p) atTop (𝓝 0)) (positive : ∀ n, 0 < (A n).p)
    (dx : Tendsto (fun n => (A n).dx) atTop (𝓝 0))
    (dy : Tendsto (fun n => (A n).dy) atTop (𝓝 0))
    (avoid : ∀ᶠ n in atTop, ∀ k ∈ Ioo (-h) h, (A n).y (θ t) k = 0 → (A n).x k < 0)
    (hits : ∀ s ∈ T, Nonempty (GapAxialHits M A (θ t) s (θ s)))
    {w s : ℝ} (hw : w ∈ T) (hs : s ∈ T) (st : s < t) (tw : t < w)
    (right : θ t < θ w) : 0 ≤ θ s ∧ θ s ≤ θ t := by
  by_cases zero : θ s = 0
  · simp [zero,up.le]
  let W := (hits w hw).some
  let S := (hits s hs).some
  have ctr := base (isOpen_Ioo.mem_nhds (inside ht))
  have bound : ∀ᶠ n in atTop, 0 < (S.lines n).heightSlope ∧ (S.lines n).heightSlope ≤ θ t := by
    filter_upwards [W.crossing_nonpos base offset dx dy (inside hw) pos window (up.trans right).ne',
      S.crossing_nonpos base offset dx dy (inside hs) pos window zero,
      W.convergeSlope.eventually_const_lt right, ctr,
      W.approach (isOpen_Ioo.mem_nhds (inside hw)),S.approach (isOpen_Ioo.mem_nhds (inside hs)),
      S.approach.eventually_lt base st,base.eventually_lt W.approach tw,avoid]
        with n rw sw gt mid wIn sIn lt₁ lt₂ cut
    exact (A n).trap (positive n) up mid sIn wIn lt₁ lt₂ cut gt rw sw
  exact ⟨ge_of_tendsto S.convergeSlope (bound.mono fun _ h => h.1.le),
    le_of_tendsto S.convergeSlope (bound.mono fun _ h => h.2)⟩

end AFEquality.Parabolic
