/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NullExtremeInteriorFrame
import AFEquality.NullExtremeInteriorChordBox

/-! Simultaneous chord patches, compact complementary-entry labels
and a bounded transverse direction on a relatively small open ball. -/

noncomputable section
namespace AFEquality.NullExtremeInterior
open Set Metric Filter Parabolic RuledQuadric
open scoped Topology

def ChordPatch.onBall {Ω f} (P : ChordPatch Ω f) {r : ℝ} (hr : 0<r)
    (inc : ball 0 r ⊆ P.O) : ChordPatch Ω f where
  O := ball 0 r
  openSet := isOpen_ball
  convexSet := convex_ball ..
  center := mem_ball_self hr
  inside := inc.trans P.inside
  slope := P.slope
  continuousSlope := P.continuousSlope.mono inc
  line x hx := P.line x (inc hx)
  along x hx z hz := P.along x (inc hx) z (inc hz)
  subgrad x hx z hz := P.subgrad x (inc hx) z (inc hz)

structure CommonPatch {Ω F a R} (S : GapNullBall Ω F a R) (σ : Equiv.Perm (Fin 3)) where
  P : ChordPatch Ω (F (σ 0))
  Q : ChordPatch Ω (F (σ 1))
  G : ChordPatch Ω (F (σ 2))
  inBall : P.O ⊆ ball a R
  inQ : P.O ⊆ Q.O
  inG : P.O ⊆ G.O
  extreme : ∀ x∈P.O, extremeOn Ω F x
  neQ : ∀ x∈P.O, P.slope x ≠ Q.slope x
  neG : ∀ x∈P.O, P.slope x ≠ G.slope x
  bounded : ∃ C : ℝ, ∀ x∈P.O, ‖Q.slope x-P.slope x‖ ≤ C
  K : Set (Space 2)
  compactK : IsCompact K
  labels : MapsTo Q.label P.O K
  base : ∀ y∈K, atHeight y 0∈Q.O

theorem exists_commonPatch {Ω F a R} (S : GapNullBall Ω F a R) (hx : (0 : Space 3) ∈ ball a R)
    (ex : ∀ᶠ z in 𝓝 (0 : Space 3), extremeOn Ω F z)
    (nh : ∀ j (v : Sphere 3), v.val ∈ gapFlatSpace Ω (F j) 0 → v.val 2 ≠ 0) :
    ∃ σ, Nonempty (CommonPatch S σ) := by
  obtain ⟨σ,dq,dg⟩ := distinguish_entry S hx ex.self_of_nhds
  obtain ⟨P⟩ := exists_chordPatch S hx ex (σ 0) (nh _)
  obtain ⟨Q⟩ := exists_chordPatch S hx ex (σ 1) (nh _)
  obtain ⟨G⟩ := exists_chordPatch S hx ex (σ 2) (nh _)
  have pq : P.slope 0 ≠ Q.slope 0 := fun h => dq (by rw [P.line _ P.center,Q.line _ Q.center,h])
  have pg : P.slope 0 ≠ G.slope 0 := fun h => dg (by rw [P.line _ P.center,G.line _ G.center,h])
  have np := P.openSet.mem_nhds P.center
  have nq := Q.openSet.mem_nhds Q.center
  have ng := G.openSet.mem_nhds G.center
  have cp := P.continuousSlope.continuousAt np
  have cq := Q.continuousSlope.continuousAt nq
  have cg := G.continuousSlope.continuousAt ng
  have ori : atHeight 0 0=0 := by ext j; fin_cases j <;> simp [atHeight]
  have basemem : (0 : Space 2) ∈ (fun y => atHeight y 0) ⁻¹' Q.O := by simpa [ori] using Q.center
  obtain ⟨c,hc,fit⟩ := Metric.isOpen_iff.mp (Q.openSet.preimage
    (continuous_atHeight.comp (continuous_id.prodMk continuous_const))) _ basemem
  let K := closedBall (0 : Space 2) (c/2)
  have base (y) (hy : y∈K) : atHeight y 0∈Q.O := fit (mem_ball.mpr ((mem_closedBall.mp hy).trans_lt (half_lt_self hc)))
  have label0 : Q.label 0=0 := by simp [ChordPatch.label,project,horizontal]
  have lab : ∀ᶠ x in 𝓝 (0 : Space 3), Q.label x∈ball 0 (c/2) :=
    (Q.continuous_label.continuousAt nq) (isOpen_ball.mem_nhds (label0 ▸ mem_ball_self (half_pos hc)))
  let C := ‖Q.slope 0-P.slope 0‖+1
  have bound : ∀ᶠ x in 𝓝 (0 : Space 3), ‖Q.slope x-P.slope x‖<C :=
    (cq.sub cp).norm (Iio_mem_nhds (by dsimp [C]; linarith))
  have near : ∀ᶠ x in 𝓝 (0 : Space 3), x∈P.O ∧ x∈Q.O ∧ x∈G.O ∧ x∈ball a R ∧ extremeOn Ω F x ∧
      P.slope x ≠ Q.slope x ∧ P.slope x ≠ G.slope x ∧ ‖Q.slope x-P.slope x‖<C ∧ Q.label x∈ball 0 (c/2) := by
    have sq := (cp.sub cq).eventually_ne (sub_ne_zero.mpr pq)
    have sg := (cp.sub cg).eventually_ne (sub_ne_zero.mpr pg)
    filter_upwards [np,nq,ng,isOpen_ball.mem_nhds hx,ex,sq,sg,bound,lab]
      with x hp hq hg hb he hn hm hc hl
    exact ⟨hp,hq,hg,hb,he,sub_ne_zero.mp hn,sub_ne_zero.mp hm,hc,hl⟩
  obtain ⟨r,hr,inc⟩ := Metric.mem_nhds_iff.mp near
  have p (x) (h : x ∈ ball (0 : Space 3) r) := inc h
  refine ⟨σ,⟨{
                P := P.onBall hr (fun _ h => (p _ h).1)
                Q := Q, G := G, K := K, compactK := isCompact_closedBall .., base := base
                inBall := fun _ h => (p _ h).2.2.2.1
                inQ := fun _ h => (p _ h).2.1
                inG := fun _ h => (p _ h).2.2.1
                extreme := fun x h => (p x h).2.2.2.2.1
                neQ := fun x h => (p x h).2.2.2.2.2.1
                neG := fun x h => (p x h).2.2.2.2.2.2.1
                bounded := ⟨C, fun x h => (p x h).2.2.2.2.2.2.2.1.le⟩
                labels := fun x h => ball_subset_closedBall (p x h).2.2.2.2.2.2.2.2 }⟩⟩

end AFEquality.NullExtremeInterior
