/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapStripFamilyGraphChoice
import AFEquality.RulingGapStripFamilyProjection
import AFEquality.RulingGapStripFamilySheets

/-! Fixed-window graph construction for a sequence of strips of straight
lines. Endpoint coverage, continuous directions, and Hausdorff convergence
produce the entire graph over a horizontal rectangle. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric
open scoped Topology

/-- Produce the fixed-window graph and the uniformly shrinking roots
directly from the incidence lines, their limiting coefficients, and
their horizontal reach. The two end lines need only bracket the window
by a fixed positive margin. -/
theorem graphs_of_converging_line_strips {R A B L H a b l h ρ g θ : ℝ}
    (left : L<A) (right : B<H) (ab : A<B) (lh : l<h) (time : a≤b)
    (clear : 0<ρ) (margin : 0<g) (positive : 0<θ)
    (X : ℕ → ℝ → Space 3) (V : ℕ → ℝ → Sphere 3)
    (inside : ∀ n, ∀ t ∈ Icc a b, X n t ∈ ball (0 : Space 3) R)
    (samples : ∀ n, ∀ t ∈ Icc a b, ∀ s ∈ ({L,H} : Set ℝ), ball (gridPoint s (X n t 1)) ρ ⊆ ball (0 : Space 3) R)
    (Xcont : ∀ n, ContinuousOn (X n) (Icc a b)) (Vcont : ∀ n, ContinuousOn (V n) (Icc a b))
    (ends : ∀ᶠ n in atTop, X n a 1+g≤l ∧ h≤X n b 1-g)
    (reach : ∀ᶠ n in atTop, Ioo l h ⊆ (fun t => X n t 1) '' Icc a b)
    (patch : ∀ s ∈ Ioo A B, ∀ t ∈ Ioo l h, gridPoint s t ∈ ball (0 : Space 3) R)
    (converge : ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ∀ t ∈ Icc a b, hausdorffDist
      (ballLineChord R (X n t) (V n t)) (horizontalRulingChord R (X n t 1))<ε)
    (C : ℕ → Fin 10 → ℝ) (poly : ∀ n, C n≠0)
    (lineEq : ∀ n, ∀ t ∈ Icc a b, ∀ s : ℝ, affineQuadratic (C n) (X n t+s • (V n t).val)=0) :
    ∃ (k : ℕ → ℕ) (η : ℕ → (ℝ×ℝ) → ℝ), StrictMono k ∧
      (∀ n, ContinuousOn (η n) (Icc A B ×ˢ Icc l h)) ∧
      TendstoUniformlyOn η (fun _ => 0) atTop (Icc A B ×ˢ Icc l h) ∧
      (∀ n z, z ∈ Icc A B ×ˢ Icc l h → |η n z|≤θ) ∧
      (∀ n y, y ∈ sweptStrip (ball 0 R) (Icc a b) (X (k n)) (fun t => (V (k n) t).val) → |height y|≤θ) ∧
      ∀ n, ∀ y ∈ graphWindow (Icc A B) (Icc l h) θ,
        y ∈ sweptStrip (ball 0 R) (Icc a b) (X (k n)) (fun t => (V (k n) t).val) ↔ height y=η n (sheetProjection y) := by
  let K := Icc A B ×ˢ Icc l h
  have compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨k,q,mk,qnz,cv,vanish⟩ := normalize_quadrics_of_chord_cover C poly X V inside (by
    intro n t ti p member
    obtain ⟨_,s,rfl⟩ := member
    exact lineEq n t ti s) reach converge
  obtain ⟨N,η,cont,shrink,roots⟩ := uniform_strip_roots_of_coefficient_limit compact cv qnz ab lh
    (fun s si t ti => vanish s t ti (patch s si t ti)) positive
  let m := fun n => k (N+n)
  have mm : StrictMono m := fun _ _ lt => mk (Nat.add_lt_add_left lt N)
  have sections := uniform_first_coordinate_sections left right ab.le clear X V inside samples converge g margin
  have thin := full_strip_height_tends_to_zero X V inside converge θ positive
  obtain ⟨n₀,tail⟩ := eventually_atTop.mp (mm.tendsto_atTop (sections.and (thin.and ends)))
  let j := fun n => n₀+n
  have mj : StrictMono j := fun _ _ h => Nat.add_lt_add_left h n₀
  have valid (n) := tail (j n) (Nat.le_add_right _ _)
  refine ⟨m ∘ j,η ∘ j,mm.comp mj,fun n => cont _,?_,?_,?_,?_⟩
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hp
    exact mj.tendsto_atTop (Metric.tendstoUniformlyOn_iff.mp shrink ε hp)
  · intro n z zk
    have bd := (roots (j n) z zk).1
    exact abs_le.mpr ⟨bd.1.le,bd.2.le⟩
  · rintro n y ⟨yin,t,ti,s,eq⟩
    exact ((valid n).2.1 _ ti y ⟨ball_subset_closedBall yin,s,eq⟩).le
  · intro n
    let i := m (j n)
    obtain ⟨sections,thin,ends⟩ := valid n
    apply strip_is_graph_on_fixed_rectangle time (Xcont i) (continuous_subtype_val.continuousOn.comp (Vcont i) (mapsTo_univ ..))
      (fun t ti => (sections t ti).1) _ _ (P:=affineQuadratic (C i)) _ _
    · intro s si
      have lo := ((sections a (left_mem_Icc.mpr time)).2 s si).2
      have hi := ((sections b (right_mem_Icc.mpr time)).2 s si).2
      dsimp only [i,Function.comp_apply]
      exact ⟨by linarith [(abs_lt.mp lo).2,ends.1],by linarith [(abs_lt.mp hi).1,ends.2]⟩
    · intro s si t ti _
      have all := ((sections t ti).2 s si).1
      refine ⟨all,(thin t ti _ ⟨ball_subset_closedBall all,_,rfl⟩).le⟩
    · rintro y ⟨_,t,ti,s,rfl⟩
      exact lineEq i t ti s
    · intro s si t ti z small root
      apply ((roots (j n) (s,t) ⟨si,ti⟩).2 _ (abs_le.mp small)).mp
      change affineQuadratic (‖C i‖⁻¹ • C i) _=0
      calc _ = ‖C i‖⁻¹*affineQuadratic (C i) (xyz s t (s*t+z)) := by dsimp [affineQuadratic]; ring
           _ = 0 := by rw [root,mul_zero]

end AFEquality.Parabolic
