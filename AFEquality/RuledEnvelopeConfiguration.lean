/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledEnvelopeCrossing
import AFEquality.RuledEnvelopeSimplex
import AFEquality.RuledQuadricRulings

/-! Production of the simultaneous replacement and the centered envelope ball. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric MeasureTheory
open scoped Classical Topology

/-- The simplex property at a point of a patched entry. -/
def boundarySimplexAt (Ω : Set (Space 3)) (g : Space 3 → ℝ) (c : Space 3) (r : ℝ) (x : Space 3) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ k ≤ 4 ∧ ∃ v : Fin k → Space 3, AffineIndependent ℝ v ∧
    (∀ i, v i ∈ sphere c r) ∧ x ∈ intrinsicInterior ℝ (convexHull ℝ (range v)) ∧
    (∀ p ∈ subgradOn Ω g x, convexHull ℝ (range v) ⊆ contactSet Ω g p) ∧
    ∃ i j, i ≠ j ∧ √2 * infDist x (sphere c r) ≤ dist (v i) (v j)

/-- The functions in the conclusions are determined pointwise by the
original triple and the ball. -/
structure SimultaneousEnvelope (Ω D P : Set (Space 3)) (F : Fin 3 → Space 3 → ℝ)
    (c : Space 3) (r : ℝ) : Prop where
  convex : ∀ i, ConvexOn ℝ Ω (ballEnvelope c r (F i))
  majorizes : ∀ i x, F i x ≤ ballEnvelope c r (F i) x
  outside : ∀ i, EqOn (ballEnvelope c r (F i)) (F i) (ball c r)ᶜ
  boundary : ∀ i, EqOn (ballEnvelope c r (F i))
    (boundaryEnvelope (sphere c r) (ballEnvelope c r (F i))) (closedBall c r)
  maximal : ∀ i (h : Space 3 → ℝ), ConvexOn ℝ (closedBall c r) h → EqOn h (F i) (sphere c r) →
    ∀ z ∈ closedBall c r, h z ≤ ballEnvelope c r (F i) z
  null : ∀ U ⊆ D, IsOpen U → mixedMongeAmpereMass Ω U (fun i => ballEnvelope c r (F i)) = 0
  values : ∀ i, EqOn (ballEnvelope c r (F i)) (F i) P
  ruled : RuledPiece Ω P (fun i => ballEnvelope c r (F i))
  sums : ∀ x ∈ P, ∀ I : Finset (Fin 3),
    let f := ∑ i ∈ I,F i
    let g := ∑ i ∈ I,ballEnvelope c r (F i)
    flatDirectionsOn Ω g x = flatDirectionsOn Ω f x ∧
      ∀ p ∈ subgradOn Ω f x, ∀ q ∈ subgradOn Ω g x,
        {y ∈ contactSet Ω g q | y-x ∈ flatDirectionsOn Ω g x} =
        {y ∈ contactSet Ω f p | y-x ∈ flatDirectionsOn Ω f x}
  diagonal : ∀ i, volume {p : Space 3 | innerSL ℝ p ∈ subgradientImage Ω (ball c r)
    (ballEnvelope c r (F i))} = 0
  simplex : ∀ i x, x ∈ ball c r → boundarySimplexAt Ω (ballEnvelope c r (F i)) c r x

/-- Simultaneous boundary envelopes for the three entries on the same ball. -/
theorem simultaneous_envelope {Ω D P : Set (Space 3)} (ho : IsOpen Ω) (hd : IsOpen D)
    (cd : Convex ℝ D) (compact : IsCompact (closure D)) (inc : closure D ⊆ Ω)
    {F : Fin 3 → Space 3 → ℝ} (hf : ∀ i, ConvexOn ℝ Ω (F i))
    (zero : mixedMongeAmpereMass Ω D F = 0) (old : RuledPiece Ω P F)
    {c : Space 3} {r : ℝ} (hr : 0 < r) (room : closedBall c r ⊆ D)
    (adapt : ∀ x ∈ ball c r, height x=0 → x ∈ P) : SimultaneousEnvelope Ω D P F c r := by
  have inside := room.trans (subset_closure.trans inc)
  have props i := ballEnvelope_properties ho (hf i) hr inside
  obtain ⟨ruled,values,sums⟩ := old.replace ho hf hr inside adapt
  have hull := convexHull_sphere_eq_closedBall c hr.le
  refine ⟨fun i => (props i).1,fun i => (props i).2.1,fun i => (props i).2.2.1,
    fun i => hull ▸ (props i).2.2.2.1,?_,mixedMass_patch_zero ho hd cd compact inc hr room F hf zero,
    values,ruled,sums,fun i => (props i).2.2.2.2,fun i x hx => ballEnvelope_contact_simplex ho (hf i) hr inside hx⟩
  intro i h hc agree z hz
  have cont := ((hf i).continuousOn ho).mono (sphere_subset_closedBall.trans inside)
  rw [ballEnvelope,piecewise_eq_of_mem _ _ _ hz]
  exact le_boundaryEnvelope (isCompact_sphere c r) cont (hull.symm ▸ hc)
    (fun _ h => (agree h).le) (hull.symm ▸ hz)

/-- Normalization data on the new round ball. A single closed, symmetric
grid supplies the two compact windows, including their transposes. -/
structure CenteredEnvelope (Ω P : Set (Space 3)) (F : Fin 3 → Space 3 → ℝ) (R r : ℝ) : Prop where
  marked : (0 : Space 3) ∈ P
  piece_inside : P ⊆ ball 0 (R/4)
  positive : 0 < r
  radius_le : r ≤ 2
  clearance : 3*r < R
  adapted : ∀ z ∈ closedBall 0 r, height z = 0 → z ∈ P
  replacement : SimultaneousEnvelope Ω (ball 0 R) P F 0 r
  windows : ∃ L : ℝ, 0 < L ∧ ∀ s t : ℝ, |s| ≤ 2*L → |t| ≤ 2*L → gridPoint s t ∈ ball 0 r ∩ P
  crossing : ∃ δ : ℝ, 0 < δ ∧ ∀ s, 0 < s → s ≤ δ → parabolicBox s ⊆ ball 0 r ∧
    noRuledBoxCrossing Ω (fun i => ballEnvelope 0 r (F i)) s

/-- The centering step of the normalized-envelope construction, with its
radius and windows. The only flat and extreme hypotheses are on the
original functions. -/
theorem centered_envelope_of_ruled_piece {Ω P : Set (Space 3)} (ho : IsOpen Ω)
    {R : ℝ} (hR : 0 < R) (inc : closedBall 0 R ⊆ Ω)
    {F : Fin 3 → Space 3 → ℝ} (hf : ∀ i, ConvexOn ℝ Ω (F i))
    (zero : mixedMongeAmpereMass Ω (ball 0 R) F = 0) (old : RuledPiece Ω P F)
    (within : P ⊆ ball 0 (R/4)) {ε : ℝ} (pos : 0 < ε)
    (near : ∀ x ∈ ball 0 ε, height x = 0 → x ∈ P) :
    ∃ r : ℝ, CenteredEnvelope Ω P F R r := by
  let r := min (min 1 (R/4)) (ε/2)
  have rp : 0 < r := lt_min (lt_min zero_lt_one (by positivity)) (half_pos pos)
  have r1 : r ≤ 1 := (min_le_left ..).trans (min_le_left ..)
  have rd : r ≤ R/4 := (min_le_left ..).trans (min_le_right ..)
  have re : r < ε := (min_le_right ..).trans_lt (half_lt_self pos)
  have small : closedBall (0 : Space 3) r ⊆ ball 0 R := closedBall_subset_ball (by linarith)
  have adapt (x : Space 3) (hx : x ∈ closedBall 0 r) := near x (closedBall_subset_ball re hx)
  have inner (x : Space 3) (hx : x ∈ ball 0 r) := adapt x (ball_subset_closedBall hx)
  have closure := closure_ball_subset_closedBall (x := (0 : Space 3)) (ε := R)
  have comp := (isCompact_closedBall (0 : Space 3) R).of_isClosed_subset isClosed_closure closure
  have rep := simultaneous_envelope ho isOpen_ball (convex_ball 0 R) comp (closure.trans inc) hf zero old rp small inner
  obtain ⟨w,wp,grid⟩ := RuledQuadric.grid_square isOpen_ball (mem_ball_self rp : (0 : Space 3) ∈ ball 0 r)
  refine ⟨r,near 0 (mem_ball_self pos) (by simp [height]),within,rp,by linarith,by linarith,
    adapt,rep,⟨w/4,by positivity,?_⟩,ruled_envelope_no_crossings ho rep.convex rep.ruled rp
      (small.trans (ball_subset_closedBall.trans inc)) inner rep.boundary⟩
  intro s t hs ht
  have mem := grid s t (by linarith) (by linarith)
  exact ⟨mem,inner _ mem (by simp [height,gridPoint])⟩

end AFEquality.Parabolic
