/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapStripFamilyLimit

/-! From closed-chord convergence to the first-coordinate sections of
the lines. Two points of the approximating chord, near the two
ends of a reference subchord, bracket every requested first coordinate. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric
open scoped Topology

private theorem bracket_line_section {R τ ε : ℝ} {a v p q : Space 3}
    (pin : p ∈ ball (0 : Space 3) R) (qin : q ∈ ball (0 : Space 3) R)
    (pl : ∃ u : ℝ, p=a+u • v) (ql : ∃ u : ℝ, q=a+u • v) (order : p 0<q 0)
    (py : p 1 ∈ Ioo (τ-ε) (τ+ε)) (qy : q 1 ∈ Ioo (τ-ε) (τ+ε)) :
    v 0≠0 ∧ ∀ s ∈ Icc (p 0) (q 0), lineAtFirstCoordinate a v s ∈ ball (0 : Space 3) R ∧
      lineAtFirstCoordinate a v s 1 ∈ Ioo (τ-ε) (τ+ε) := by
  obtain ⟨u,hu⟩ := pl
  obtain ⟨w,hw⟩ := ql
  have nz : v 0≠0 := by intro zero; simpa [hu,hw,PiLp.add_apply,PiLp.smul_apply,zero] using order
  refine ⟨nz,fun s hs => ?_⟩
  let h := (s-p 0)/(q 0-p 0)
  have pos := sub_pos.mpr order
  have h₀ : 0≤h := div_nonneg (sub_nonneg.mpr hs.1) pos.le
  have h₁ : h≤1 := (div_le_iff₀ pos).mpr (by linarith [hs.2])
  have sum : (1-h)+h=1 := by ring
  let z := (1-h) • p+h • q
  have near : z ∈ ball (0 : Space 3) R := (convex_ball _ _) pin qin (sub_nonneg.mpr h₁) h₀ sum
  have second : z 1 ∈ Ioo (τ-ε) (τ+ε) := (convex_Ioo _ _) py qy (sub_nonneg.mpr h₁) h₀ sum
  have first : z 0=s := by
    change (1-h)*p 0+h*q 0=s
    have ratio : h*(q 0-p 0)=s-p 0 := div_mul_cancel₀ _ pos.ne'
    linarith only [ratio]
  have line : ∃ r : ℝ, z=a+r • v := by
    refine ⟨(1-h)*u+h*w,?_⟩
    dsimp only [z]
    rw [hu,hw]
    module
  have atS := lineAtFirstCoordinate_eq nz line
  rw [first] at atS
  exact ⟨atS.symm ▸ near,atS.symm ▸ second⟩

/-- Uniformly over all the lines of the family, intersecting the line
with the first-coordinate planes over the smaller window gives points
inside the ball and second coordinates uniformly close to their
ruling labels. The room and margin hypotheses are fixed positive distances. -/
theorem uniform_first_coordinate_sections {R A B L H ρ : ℝ} (left : L<A) (right : B<H) (order : A≤B)
    (clearance : 0<ρ) {I : Set ℝ} (X : ℕ → ℝ → Space 3) (V : ℕ → ℝ → Sphere 3)
    (inside : ∀ n, ∀ t ∈ I, X n t ∈ ball (0 : Space 3) R)
    (sampleRoom : ∀ n, ∀ t ∈ I, ∀ s ∈ ({L,H} : Set ℝ), ball (gridPoint s (X n t 1)) ρ ⊆ ball (0 : Space 3) R)
    (converge : ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ∀ t ∈ I, hausdorffDist
      (ballLineChord R (X n t) (V n t)) (horizontalRulingChord R (X n t 1)) < ε) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ∀ t ∈ I, (V n t).val 0≠0 ∧ ∀ s ∈ Icc A B,
      lineAtFirstCoordinate (X n t) (V n t).val s ∈ ball (0 : Space 3) R ∧
      |lineAtFirstCoordinate (X n t) (V n t).val s 1-X n t 1|<ε := by
  intro ε positive
  let m := min (min ε ρ) (min (A-L) (H-B))
  have mp : 0<m := lt_min (lt_min positive clearance) (lt_min (sub_pos.mpr left) (sub_pos.mpr right))
  have me : m≤ε := (min_le_left _ _).trans (min_le_left _ _)
  have mr : m≤ρ := (min_le_left _ _).trans (min_le_right _ _)
  have ml : m≤A-L := (min_le_right _ _).trans (min_le_left _ _)
  have mh : m≤H-B := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [converge m mp] with n close
  intro t ti
  let τ := X n t 1
  have finite : hausdorffEDist (ballLineChord R (X n t) (V n t)) (horizontalRulingChord R τ)≠⊤ := by
    apply hausdorffEDist_ne_top_of_nonempty_of_bounded
    · exact ⟨X n t,ball_subset_closedBall (inside _ _ ti),0,by simp⟩
    · exact ⟨gridPoint 0 τ,ball_subset_closedBall (grid_center_mem_ball (inside _ _ ti)),by simp [gridPoint],by simp [gridPoint]⟩
    · exact isBounded_closedBall.subset (fun _ h => h.1)
    · exact isBounded_closedBall.subset (fun _ h => h.1)
  have sample (s : ℝ) (edge : s ∈ ({L,H} : Set ℝ)) :
      ∃ p ∈ ballLineChord R (X n t) (V n t), p ∈ ball (0 : Space 3) R ∧ |p 0-s|<m ∧ p 1 ∈ Ioo (τ-ε) (τ+ε) := by
    have room := sampleRoom n t ti s edge
    have picked : gridPoint s τ ∈ horizontalRulingChord R τ :=
      ⟨ball_subset_closedBall (room (mem_ball_self clearance)),by simp [gridPoint],by simp [gridPoint]⟩
    obtain ⟨p,pin,near⟩ := exists_dist_lt_of_hausdorffDist_lt' picked (close t ti) finite
    have xbd : |p 0-s|<m := by simpa [Real.dist_eq,gridPoint] using (PiLp.dist_apply_le p (gridPoint s τ) 0).trans_lt near
    have ybd : |p 1-τ|<m := by simpa [Real.dist_eq,gridPoint] using (PiLp.dist_apply_le p (gridPoint s τ) 1).trans_lt near
    have abs := abs_lt.mp (ybd.trans_le me)
    exact ⟨p,pin,room (mem_ball.mpr (near.trans_le mr)),xbd,by constructor <;> linarith [abs.1,abs.2]⟩
  obtain ⟨p,pl,pin,px,py⟩ := sample L (by simp)
  obtain ⟨q,ql,qin,qx,qy⟩ := sample H (by simp)
  have first : p 0<A := by linarith [(abs_lt.mp px).2]
  have last : B<q 0 := by linarith [(abs_lt.mp qx).1]
  obtain ⟨nz,sections⟩ := bracket_line_section pin qin pl.2 ql.2 ((first.trans_le order).trans last) py qy
  refine ⟨nz,fun s hs => ?_⟩
  obtain ⟨yn,yi⟩ := sections s ⟨first.le.trans hs.1,hs.2.trans last.le⟩
  exact ⟨yn,abs_lt.mpr ⟨by linarith [yi.1],by linarith [yi.2]⟩⟩

end AFEquality.Parabolic
