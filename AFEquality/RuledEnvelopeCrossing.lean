/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledEnvelopeFlats
import AFEquality.EnvelopeBoxAssignment
import AFEquality.LocalSupportConverse

/-! All three contact crossing exclusions for the normalized envelope. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter Extrusion
open scoped Classical Topology

theorem graph_chord_same_ruling {Ω : Set (Space 3)} {f : Space 3 → ℝ} {a b : Space 3}
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (inside : ∀ t ∈ Icc (0:ℝ) 1, chord t a b ∈ Ω)
    (aff : ∀ t ∈ Icc (0:ℝ) 1, f (chord t a b) = (1-t)*f a+t*f b) (i : Fin 3)
    (rule : ∀ d ∈ flatDirectionsOn Ω f (chord s a b), graphRulingDirection i (chord s a b) d) :
    sameRuling a b := by
  let t := min s (1-s)
  have pos : 0 < t := lt_min hs.1 (sub_pos.mpr hs.2)
  have lo : t ≤ s := min_le_left ..
  have hi : t ≤ 1-s := min_le_right ..
  have u : s+t ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.1],by linarith⟩
  have l : s-t ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith [hs.2]⟩
  have plus : chord (s+t) a b=chord s a b+t • (b-a) := by dsimp [chord]; module
  have minus : chord (s-t) a b=chord s a b-t • (b-a) := by dsimp [chord]; module
  have dir := rule (b-a) ⟨t,pos,plus ▸ inside _ u,minus ▸ inside _ l,by
    rw [← plus,← minus,aff _ u,aff _ l,aff s (Ioo_subset_Icc_self hs)]; ring⟩
  unfold graphRulingDirection at dir
  simp only [PiLp.sub_apply,chord,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at dir
  split at dir
  · have e := (sub_eq_zero.mp dir.1).symm
    exact Or.inl ⟨e,by rw [← e] at dir; convert dir.2 using 1; ring⟩
  · have e := (sub_eq_zero.mp dir.1).symm
    exact Or.inr ⟨e,by rw [← e] at dir; convert dir.2 using 1; ring⟩

private theorem axis_ends {y : Space 3} {k : Fin 3} {r : ℝ} (hr : 0 < r)
    (hy : y ∈ sphere 0 r) (axis : y = EuclideanSpace.single k (y k)) :
    y = EuclideanSpace.single k (-2*(r/2)) ∨ y = EuclideanSpace.single k (2*(r/2)) := by
  have abs : |y k| = r := by
    have e := mem_sphere_zero_iff_norm.mp hy
    calc |y k| = ‖EuclideanSpace.single k (y k)‖ := by simp
         _ = r := (congrArg norm axis).symm.trans e
  have val := abs_eq_abs.mp (abs.trans (abs_of_pos hr).symm)
  rcases val with h | h
  · exact Or.inr (axis.trans (congrArg (EuclideanSpace.single k) (by linarith)))
  · exact Or.inl (axis.trans (congrArg (EuclideanSpace.single k) (by linarith)))

/-- For each entry its lateral facet pair and the vertical pair are forbidden.
Consequently the assignment of entries 0, 1, 2 to pairs 0, 1, 2 is valid. -/
def noRuledBoxCrossing (Ω : Set (Space 3)) (F : Fin 3 → Space 3 → ℝ) (s : ℝ) : Prop :=
  ∀ i p x, x ∈ parabolicBox s → ∀ y, y ∈ parabolicBox s →
    x ∈ contactSet Ω (F i) p → y ∈ contactSet Ω (F i) p →
    (x (if i=0 then 0 else 1) = -s → y (if i=0 then 0 else 1) = s → False) ∧
    (x 2 = -(2*s^2) → y 2 = 2*s^2 → False)

theorem ruled_envelope_no_crossings {Ω P : Set (Space 3)} (ho : IsOpen Ω)
    {G : Fin 3 → Space 3 → ℝ} (hg : ∀ i, ConvexOn ℝ Ω (G i)) (piece : RuledPiece Ω P G)
    {r : ℝ} (hr : 0 < r) (inc : closedBall 0 r ⊆ Ω)
    (adapt : ∀ x ∈ ball 0 r, height x=0 → x ∈ P)
    (env : ∀ i, EqOn (G i) (boundaryEnvelope (sphere 0 r) (G i)) (closedBall 0 r)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s, 0 < s → s ≤ δ → parabolicBox s ⊆ ball 0 r ∧ noRuledBoxCrossing Ω G s := by
  let S := sphere (0 : Space 3) r
  let N := ball (0 : Space 3) r
  have hull : convexHull ℝ S = closedBall 0 r := convexHull_sphere_eq_closedBall 0 hr.le
  have inter : interior (convexHull ℝ S) = N := by rw [hull,interior_closedBall _ hr.ne']
  have zN : 0 ∈ N := mem_ball_self hr
  have center := adapt 0 zN (by simp [height])
  have sub : N ⊆ Ω := ball_subset_closedBall.trans inc
  obtain ⟨δ₀,pos₀,small⟩ := parabolicBox_subset_nhds (isOpen_ball.mem_nhds zN)
  let side (i : Fin 3) : Fin 3 := if i=0 then 0 else 1
  have each (i : Fin 3) : ∃ δ : ℝ, 0 < δ ∧ ∀ s, 0 < s → s ≤ δ → s ≤ δ₀ →
      ∀ p x, x ∈ parabolicBox s → ∀ y, y ∈ parabolicBox s →
      x ∈ contactSet Ω (G i) p → y ∈ contactSet Ω (G i) p →
      (x (side i) = -s → y (side i) = s → False) ∧
      (x 2 = -(2*s^2) → y 2 = 2*s^2 → False) := by
    obtain ⟨B,_,rep⟩ := exists_body_chart_eqOn (0 : Fin 4) ho (isCompact_closedBall 0 r) inc
      (hg i) ⟨0,ball_subset_closedBall zN⟩
    let f := chartFunction 0 B
    have fc := convexOn_chartFunction (0 : Fin 4) B
    have repN : EqOn f (G i) N := rep.mono ball_subset_closedBall
    have same {x : Space 3} (hx : x ∈ N) : flatDirectionsOn univ f x=flatDirectionsOn Ω (G i) x :=
      local_flat_eq_of_agree isOpen_univ ho isOpen_ball (subset_univ _) sub hx fc (hg i) repN
    have eqS : EqOn f (G i) S := rep.mono sphere_subset_closedBall
    have graphEq := (show EqOn (fun x => (x,f x)) (fun x => (x,G i x)) S from
      fun x hx => congrArg (Prod.mk x) (eqS hx)).image_eq
    have self : EqOn f (boundaryEnvelope S f) (convexHull ℝ S) := by
      intro x hx
      rw [hull] at hx
      calc
        f x = G i x := rep hx
        _ = boundaryEnvelope S (G i) x := env i hx
        _ = boundaryEnvelope S f x := by
          unfold boundaryEnvelope boundaryGraphHull
          rw [graphEq]
    have rule (a : Space 3) (ha : a ∈ interior (convexHull ℝ S)) (b : Space 3)
        (hb : b ∈ interior (convexHull ℝ S)) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1)
        (level : height (chord s a b)=0)
        (aff : ∀ t ∈ Icc (0:ℝ) 1, f (chord t a b)=(1-t)*f a+t*f b) : sameRuling a b := by
      rw [inter] at ha hb
      have zn : chord s a b ∈ N := (convex_ball 0 r) ha hb (sub_nonneg.mpr hs.2.le) hs.1.le (by ring)
      exact graph_chord_same_ruling hs (fun _ _ => mem_univ _) aff i
        (fun d hd => (piece.ruling i _ (adapt _ zn level) d).mp (same zn ▸ hd))
    have ends (y : Space 3) (hy : y ∈ S) (flat : y ∈ symmetricFlatDirections f 0) :
        y = EuclideanSpace.single (if i=0 then 1 else 0 : Fin 3) (-2*(r/2)) ∨
        y = EuclideanSpace.single (if i=0 then 1 else 0 : Fin 3) (2*(r/2)) := by
      have dir := (piece.ruling i _ center y).mp (same zN ▸ (flatDirectionsOn_univ f 0).symm ▸ flat)
      apply axis_ends hr hy
      by_cases h : i=0 <;> simp [graphRulingDirection,h] at dir <;> ext j <;>
        fin_cases j <;> simp [h,dir.1,dir.2]
    have cross : ∃ δ : ℝ, 0 < δ ∧ ∀ s, 0 < s → s ≤ δ → ∀ p, ∀ x ∈ parabolicBox s, ∀ y ∈ parabolicBox s,
        x ∈ contactSet univ f p → y ∈ contactSet univ f p →
        (x (side i) = -s → y (side i) = s → False) ∧ (x 2 = -(2*s^2) → y 2 = 2*s^2 → False) := by
      by_cases h : i=0
      · simpa [side,h] using envelope_no_ruling_crossing (isCompact_sphere 0 r) isOpen_univ (subset_univ _)
          (inter.symm ▸ zN) fc self (half_pos hr) (fun y hy hd => by simpa only [if_pos h] using ends y hy hd) rule
      · simpa [side,h] using envelope_no_exchanged_crossing (isCompact_sphere 0 r) isOpen_univ (subset_univ _)
          (inter.symm ▸ zN) fc self (half_pos hr) (fun y hy hd => by simpa only [if_neg h] using ends y hy hd) rule
    obtain ⟨δ,pos,ex⟩ := cross
    refine ⟨δ,pos,?_⟩
    intro s sp sd s₀ p x bx y by' cx cy
    have touch {a : Space 3} (ba : a ∈ parabolicBox s) (ca : a ∈ contactSet Ω (G i) p) :
        a ∈ contactSet univ f p := by
      have an := small s sp s₀ ba
      refine ⟨mem_univ a,?_⟩
      rw [subgradOn_eq_of_eventuallyEq isOpen_univ ho fc (hg i) (mem_univ a) ca.1
        (Filter.mem_of_superset (isOpen_ball.mem_nhds an) repN)]
      exact ca.2
    exact ex s sp sd p x bx y by' (touch bx cx) (touch by' cy)
  choose δ pos ex using each
  refine ⟨min δ₀ (min (δ 0) (min (δ 1) (δ 2))),lt_min pos₀ (lt_min (pos 0) (lt_min (pos 1) (pos 2))),?_⟩
  intro s hs h
  have s₀ := h.trans (min_le_left ..)
  refine ⟨small s hs s₀,fun i => ex i s hs (h.trans ((min_le_right ..).trans ?_)) s₀⟩
  fin_cases i
  · exact min_le_left ..
  · exact (min_le_right ..).trans (min_le_left ..)
  · exact (min_le_right ..).trans (min_le_right ..)

end AFEquality.Parabolic
