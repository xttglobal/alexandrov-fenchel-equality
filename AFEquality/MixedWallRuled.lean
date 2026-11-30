/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MixedWallPlane
import AFEquality.RuledEnvelopeConfiguration
import AFEquality.RuledWallGeometry
import AFEquality.BoxWallContacts

/-! Confinement for the centered replacement of the original triple.
The only data at the wall point are its two kink intervals. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric
open scoped RealInnerProductSpace

theorem normalize_wall_normal (N : Space 3 →L[ℝ] ℝ) (nz : N≠0) :
    ∃ n : Space 3, ∃ a : ℝ, ‖n‖=1 ∧ 0<a ∧ N=a • innerSL ℝ n := by
  let d := (InnerProductSpace.toDual ℝ (Space 3)).symm N
  have eq : innerSL ℝ d=N := (InnerProductSpace.toDual ℝ (Space 3)).apply_symm_apply N
  have nonzero : d≠0 := by intro z; simp [z] at eq; exact nz eq.symm
  have pos := norm_pos_iff.mpr nonzero
  refine ⟨‖d‖⁻¹ • d,‖d‖,?_,pos,?_⟩
  · simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr pos.le),pos.ne']
  · ext v
    change N v = ‖d‖ * ⟪‖d‖⁻¹ • d,v⟫
    rw [← eq,innerSL_apply_apply,real_inner_smul_left,← mul_assoc,mul_inv_cancel₀ pos.ne',one_mul]

private theorem wall_midpoint_bounds {Ω : Set (Space 3)} {f : Space 3 → ℝ} {x : Space 3}
    (xd : x ∈ Ω) (p N : Space 3 →L[ℝ] ℝ) {h : ℝ} (pos : 0<h)
    (fiber : subgradOn Ω f x=(fun t : ℝ => p+t • N) '' Icc 0 h)
    (n : Space 3) {a : ℝ} (norm : N=a • innerSL ℝ n) :
    let q := wallMiddleSlope p N h
    x ∈ contactSet Ω f q ∧ q-((h/2)*a) • innerSL ℝ n ∈ subgradOn Ω f x ∧
      q+((h/2)*a) • innerSL ℝ n ∈ subgradOn Ω f x := by
  intro q
  have atSlope (t : ℝ) (ht : t ∈ Icc 0 h) : p+t • N ∈ subgradOn Ω f x := fiber ▸ ⟨t,ht,rfl⟩
  have mid : x ∈ contactSet Ω f q := ⟨xd,atSlope _ ⟨(half_pos pos).le,half_le_self pos.le⟩⟩
  have shift : ((h/2)*a) • innerSL ℝ n=(h/2) • N := by rw [norm,smul_smul]
  refine ⟨mid,?_,?_⟩
  · simpa [q,wallMiddleSlope,shift] using atSlope 0 ⟨le_rfl,pos.le⟩
  · rw [shift]
    change p+(h/2) • N+(h/2) • N ∈ _
    rw [add_assoc,← add_smul,add_halves]
    exact atSlope h ⟨pos.le,le_rfl⟩

/-- Uniform compact containment of the two complete middle-slope contacts.
The radius works for every location and kink pair of the selected entries. -/
theorem CenteredEnvelope.compact_mixed_wall {Ω P : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ}
    {R b : ℝ} (env : CenteredEnvelope Ω P F R b) (op : IsOpen Ω)
    (inside : closedBall (0 : Space 3) R ⊆ Ω) {i : Fin 3} (idx : i≠0) :
    let f (j : Fin 3) := ballEnvelope 0 b (F j)
    ∃ δ > (0:ℝ), ∀ r, 0<r → r≤δ → ∀ x ∈ parabolicBox r,
      ∀ N : Space 3 →L[ℝ] ℝ, N≠0 → ∀ (p q : Space 3 →L[ℝ] ℝ) (u v : ℝ),
      0<u → 0<v → subgradOn Ω (f 0) x=(fun t : ℝ => p+t • N) '' Icc 0 u →
      subgradOn Ω (f i) x=(fun t : ℝ => q+t • N) '' Icc 0 v →
      let C := contactSet Ω (f 0) (wallMiddleSlope p N u) ∩ contactSet Ω (f i) (wallMiddleSlope q N v)
      IsCompact C ∧ C ⊆ ball 0 b := by
  intro f
  let A := env.replacement
  have bp := env.positive
  have room := closedBall_subset_closedBall (x := (0 : Space 3)) (show b≤R by linarith [env.clearance])
  have inc := room.trans inside
  have cv (j) : ConvexOn ℝ Ω (f j) := A.convex j
  have adapt (z : Space 3) (hz : z ∈ ball 0 b) := env.adapted z (ball_subset_closedBall hz)
  have u := A.ruled.odd_affinity op (convex_ball 0 b) (ball_subset_closedBall.trans inc) adapt (cv 0)
  obtain ⟨ua,uf⟩ := swap_odd_rulings u.1 u.2
  obtain ⟨fa,ff⟩ := A.ruled.double_affinity op (convex_ball 0 b) (ball_subset_closedBall.trans inc) adapt idx (cv i)
  let e (j : Fin 3) := EuclideanSpace.single j (1:ℝ)
  have dirs {j : Fin 3} (nj : j≠0) : flatDirectionsOn Ω (f j) 0 ⊆ (ℝ ∙ e 0 : Submodule ℝ _) := by
    intro d hd
    have h := (A.ruled.ruling j 0 env.marked d).mp hd
    simp [graphRulingDirection,nj] at h
    apply Submodule.mem_span_singleton.mpr
    refine ⟨d 0,?_⟩
    ext k
    fin_cases k <;> simp [e,EuclideanSpace.single_apply,Pi.single_apply,h.1,h.2]
  have odd : flatDirectionsOn Ω (f 0) 0 ⊆ (ℝ ∙ e 1 : Submodule ℝ _) := by
    intro d hd
    have h := (A.ruled.ruling 0 0 env.marked d).mp hd
    simp [graphRulingDirection] at h
    apply Submodule.mem_span_singleton.mpr
    refine ⟨d 1,?_⟩
    ext k
    fin_cases k <;> simp [e,EuclideanSpace.single_apply,Pi.single_apply,h.1,h.2]
  obtain ⟨s,sp,gr⟩ := env.windows
  let L := min s 1
  have lp : 0<L := lt_min sp zero_lt_one
  have patch (t) (ht : t ∈ Icc (-L) L) (z) (hz : z ∈ Icc (-L) L) :
      gridPoint z t ∈ ball 0 b ∧ swapHorizontal (gridPoint z t) ∈ ball 0 b := by
    have sl : L≤s := min_le_left .. 
    have zz := abs_le.mpr hz
    have tt := abs_le.mpr ht
    rw [swap_gridPoint]
    exact ⟨(gr z t (by linarith) (by linarith)).1,(gr t z (by linarith) (by linarith)).1⟩
  have hull := convexHull_sphere_eq_closedBall (0 : Space 3) bp.le
  have base : (0 : Space 3) ∈ interior (convexHull ℝ (sphere 0 b)) := by
    rw [hull,interior_closedBall _ bp.ne']; exact mem_ball_self bp
  have apart : (0 : Space 3) ∉ sphere 0 b := by simpa using bp.ne
  obtain ⟨δ,dp,conf⟩ := compact_mixed_contacts_near_piece (isCompact_sphere 0 b) op (hull ▸ inc)
    base apart isOpen_ball (mem_ball_self bp) (ball_subset_closedBall.trans inc) (cv 0) (cv i)
    (hull ▸ A.boundary 0) (hull ▸ A.boundary i) odd (dirs idx) fa ff ua uf lp
    ((min_le_right .. : L≤1).trans (by norm_num)) lp patch
  obtain ⟨η,hη,small⟩ := env.crossing
  refine ⟨min δ η,lt_min dp hη,?_⟩
  intro r hr cap x xb N nz p q u v hu hv eu ev C
  have xd := inc (ball_subset_closedBall ((small r hr (cap.trans (min_le_right ..))).1 xb))
  obtain ⟨n,a,unit,ap,rep⟩ := normalize_wall_normal N nz
  obtain ⟨xu,_,up⟩ := wall_midpoint_bounds xd p N hu eu n rep
  obtain ⟨xf,fm,fp⟩ := wall_midpoint_bounds xd q N hv ev n rep
  exact conf r hr (cap.trans (min_le_left ..)) x xb n _ _ _ _ unit
    (mul_pos (half_pos hu) ap) (mul_pos (half_pos hv) ap) xu xf up fm fp

/-- A mixed box witness always has the odd entry in its first kink slot.
The same radius can be chosen before the omitted double entry is selected. -/
theorem CenteredEnvelope.compact_mixed_pair {Ω P : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ}
    {R b : ℝ} (env : CenteredEnvelope Ω P F R b) (op : IsOpen Ω)
    (inside : closedBall (0 : Space 3) R ⊆ Ω) :
    let f (j : Fin 3) := ballEnvelope 0 b (F j)
    ∃ δ > (0:ℝ), ∀ r, 0<r → r≤δ → ∀ x ∈ parabolicBox r, ∀ (o : Fin 3), o≠0 →
      ∀ (N : Space 3 →L[ℝ] ℝ), N≠0 → ∀ (p : Fin 2 → Space 3 →L[ℝ] ℝ) (h : Fin 2 → ℝ),
      (∀ j, 0<h j) →
      (∀ j, subgradOn Ω (f (o.succAbove j)) x=(fun t : ℝ => p j+t • N) '' Icc 0 (h j)) →
      let C (j : Fin 2) := contactSet Ω (f (o.succAbove j)) (wallMiddleSlope (p j) N (h j))
      IsCompact (C 0 ∩ C 1) ∧ C 0 ∩ C 1 ⊆ ball 0 b := by
  intro f
  obtain ⟨δ₁,d₁,c₁⟩ := env.compact_mixed_wall op inside (i:=1) (by decide)
  obtain ⟨δ₂,d₂,c₂⟩ := env.compact_mixed_wall op inside (i:=2) (by decide)
  refine ⟨min δ₁ δ₂,lt_min d₁ d₂,?_⟩
  intro r hr cap x xb o omitted N nz p h pos fiber C
  fin_cases o
  · exact (omitted rfl).elim
  · exact c₂ r hr (cap.trans (min_le_right ..)) x xb N nz (p 0) (p 1) (h 0) (h 1)
      (pos 0) (pos 1) (fiber 0) (fiber 1)
  · exact c₁ r hr (cap.trans (min_le_left ..)) x xb N nz (p 0) (p 1) (h 0) (h 1)
      (pos 0) (pos 1) (fiber 0) (fiber 1)

end AFEquality.Parabolic
