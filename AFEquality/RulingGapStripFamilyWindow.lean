/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapStripFamilyObstruction
import AFEquality.RulingGapStripFamilyDirections

/-! Selection of the entire rectangle and its endpoint margins at a
limit stem. Only the interiority of the marked limit point is required. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter
open scoped Topology

def oppositeRulingDirection (v : Sphere 3) : Sphere 3 :=
  ⟨-v.val,mem_sphere_zero_iff_norm.mpr (by rw [norm_neg,mem_sphere_zero_iff_norm.mp v.property])⟩

@[simp] theorem oppositeRulingDirection_val (v : Sphere 3) : (oppositeRulingDirection v).val= -v.val := rfl

theorem continuous_oppositeRulingDirection : Continuous oppositeRulingDirection :=
  Continuous.subtype_mk continuous_subtype_val.neg _

theorem DoubleChordStrip.reverse {R σ δ : ℝ} {E : Set (Space 3)} {F : Space 3 → ℝ}
    {W : Space 3} {D : Sphere 3} {V : ℝ → Sphere 3} {C : Fin 10 → ℝ}
    (strip : DoubleChordStrip R σ δ E F W D V C) :
    DoubleChordStrip R σ δ E F W (oppositeRulingDirection D) (fun t => V (-t)) C := by
  have flip {t : ℝ} (ti : t ∈ Ioo (-δ) δ) : -t ∈ Ioo (-δ) δ := ⟨by linarith [ti.2],by linarith [ti.1]⟩
  have same (t : ℝ) : W+t • (oppositeRulingDirection D).val=W+(-t) • D.val := by simp
  refine ⟨strip.polynomial_ne,?_,strip.direction_continuous.comp continuous_neg.continuousOn (fun _ => flip),?_,?_,?_,?_,?_⟩
  · intro s t eq
    change W+s • (oppositeRulingDirection D).val=W+t • (oppositeRulingDirection D).val at eq
    have val := strip.parameter_injective (show W+(-s) • D.val=W+(-t) • D.val by simpa only [same] using eq)
    linarith
  · intro t ti; rw [same]; exact strip.extreme _ (flip ti)
  · intro t ti; rw [same]; exact strip.affine _ (flip ti)
  · intro t ti; rw [same]; exact strip.polynomial _ (flip ti)
  · intro s si t ti ne
    simpa only [same] using strip.disjoint _ (flip si) _ (flip ti) (fun eq => ne (neg_injective eq))
  · intro t ti; rw [same]; exact strip.side _ (flip ti)

private theorem limiting_grid_room {R : ℝ} {w : Space 3} (inside : w ∈ ball (0 : Space 3) R) (level : height w=0) :
    ∃ h ρ : ℝ, 0<h ∧ 0<ρ ∧ ∀ s t, |s-w 0|<h → |t-w 1|<h →
      ball (gridPoint s t) ρ ⊆ ball (0 : Space 3) R := by
  obtain ⟨r,rp,room⟩ := Metric.isOpen_iff.mp isOpen_ball w inside
  let z := (w 0,w 1)
  have center : gridPoint (w 0) (w 1)=w := by ext i; fin_cases i <;> simp [gridPoint,← sub_eq_zero.mp level]
  have cg : Continuous (fun z : ℝ×ℝ => gridPoint z.1 z.2) := by unfold gridPoint xyz; fun_prop
  obtain ⟨h,hp,small⟩ := Metric.isOpen_iff.mp (isOpen_ball.preimage cg) z (by change gridPoint (w 0) (w 1)∈ball w (r/2); rw [center]; exact mem_ball_self (half_pos rp))
  refine ⟨h,r/2,hp,half_pos rp,fun s t hs ht y hy => room ?_⟩
  have mp : (s,t)∈ball z h := mem_ball.mpr (by rw [Prod.dist_eq]; exact max_lt hs ht)
  have gd := mem_ball.mp (small mp)
  exact mem_ball.mpr ((dist_triangle y (gridPoint s t) w).trans_lt (by linarith [mem_ball.mp hy]))

/-- Given an oriented converging odd stem, choose a nondegenerate source
subinterval, the horizontal and transverse intervals, positive chart
clearance and a tail of the line family satisfying all of the fixed
rectangle geometry needed for the strip coverage. -/
theorem fixed_window_for_converging_stems {R δ : ℝ} (dp : 0<δ) {w : Space 3} {d : Sphere 3}
    (inside : w ∈ ball (0 : Space 3) R) (level : height w=0) (dp₁ : 0<d.val 1)
    {W : ℕ → Space 3} {D : ℕ → Sphere 3} (cw : Tendsto W atTop (𝓝 w)) (cd : Tendsto D atTop (𝓝 d)) :
    ∃ A B L H ρ g a b l h : ℝ, L<A ∧ B<H ∧ A<B ∧ l<h ∧ a≤b ∧ Icc a b ⊆ Ioo (-δ) δ ∧ 0<ρ ∧ 0<g ∧
      (∀ s ∈ Ioo A B, ∀ t ∈ Ioo l h, gridPoint s t ∈ ball (0 : Space 3) R) ∧
      (∀ t ∈ Icc a b, w+t • d.val ∈ ball (0 : Space 3) R) ∧
      ∀ᶠ n in atTop, ((W n+a • (D n).val) 1+g≤l ∧ h≤(W n+b • (D n).val) 1-g) ∧
        ∀ t ∈ Icc a b, ∀ s ∈ ({L,H} : Set ℝ), ball (gridPoint s ((W n+t • (D n).val) 1)) ρ ⊆ ball (0 : Space 3) R := by
  obtain ⟨h,ρ,hp,rp,room⟩ := limiting_grid_room inside level
  obtain ⟨r,radius,anchorRoom⟩ := Metric.isOpen_iff.mp isOpen_ball w inside
  let a := min (min (δ/2) (h/4)) (r/2)
  have ap : 0<a := lt_min (lt_min (half_pos dp) (by positivity)) (half_pos radius)
  have aδ : a ≤ δ/2 := (min_le_left _ _).trans (min_le_left _ _)
  have ah : a ≤ h/4 := (min_le_left _ _).trans (min_le_right _ _)
  have ar : a ≤ r/2 := min_le_right _ _
  let v := d.val 1
  have vpos : 0<v := dp₁
  have unit (u : Sphere 3) : |u.val 1|≤1 := by simpa [Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp u.property] using PiLp.norm_apply_le u.val 1
  have vLe : v≤1 := (le_abs_self _).trans (unit d)
  have prod := mul_pos ap vpos
  have span : a*v≤a := by simpa using mul_le_mul_of_nonneg_left vLe ap.le
  let g := a*v/4
  let l := w 1-a*v/2
  let top := w 1+a*v/2
  refine ⟨w 0-h/4,w 0+h/4,w 0-h/2,w 0+h/2,ρ,g,-a,a,l,top,
    by linarith,by linarith,by linarith,by dsimp [l,top]; linarith,by linarith,
    fun t ti => ⟨by linarith [ti.1],by linarith [ti.2]⟩,rp,by dsimp [g]; positivity,?_,?_,?_⟩
  · intro s si t ti
    apply room s t (abs_lt.mpr ⟨by linarith [si.1],by linarith [si.2]⟩) _ (mem_ball_self rp)
    dsimp [l,top] at ti
    exact abs_lt.mpr ⟨by linarith [ti.1],by linarith [ti.2]⟩
  · intro t ti
    apply anchorRoom (mem_ball.mpr ?_)
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp d.property,mul_one]
    exact (abs_le.mpr ti).trans_lt (by linarith)
  · have first := ((PiLp.continuous_apply 2 _ 1).tendsto w).comp cw
    have second := ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).continuousAt.tendsto.comp cd
    have low := (first.add (second.const_mul (-a))).eventually_lt_const (show w 1+(-a)*v<l-g by dsimp [l,g]; linarith)
    have high := (first.add (second.const_mul a)).eventually_const_lt (show top+g<w 1+a*v by dsimp [top,g]; linarith)
    filter_upwards [low,high,first (ball_mem_nhds (w 1) (show 0<h/4 by positivity))] with n lower upper near
    change W n 1+(-a)*(D n).val 1<l-g at lower
    change top+g<W n 1+a*(D n).val 1 at upper
    refine ⟨⟨?_,?_⟩,?_⟩
    · change W n 1+(-a)*(D n).val 1+g≤l; linarith
    · change top≤W n 1+a*(D n).val 1-g; linarith
    · intro t ti s edge
      apply room
      · rcases edge with (rfl|hs)
        · rw [sub_sub_cancel_left,abs_neg,abs_of_pos (by positivity : 0<h/2)]; linarith
        · have e : s=w 0+h/2 := hs
          rw [e,add_sub_cancel_left,abs_of_pos (by positivity : 0<h/2)]; linarith
      · have near₁ := mem_ball.mp near
        change |W n 1-w 1|<h/4 at near₁
        have bd : |t*(D n).val 1|≤a := by rw [abs_mul]; exact (mul_le_mul (abs_le.mpr ti) (unit _) (abs_nonneg _) ap.le).trans_eq (mul_one _)
        change |W n 1+t*(D n).val 1-w 1|<h
        rw [show W n 1+t*(D n).val 1-w 1=(W n 1-w 1)+t*(D n).val 1 by ring]
        exact (abs_add_le ..).trans_lt (by linarith)

end AFEquality.Parabolic
