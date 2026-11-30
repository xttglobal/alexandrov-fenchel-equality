/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.EnvelopeMixedMass
import AFEquality.EnvelopeFlatContact
import AFEquality.EnvelopeNullMass
import AFEquality.MinimalContactFace
import AFEquality.RulingGapSegments

/-! Simultaneous boundary envelopes on a ruled graph piece. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter MeasureTheory
open scoped Classical Topology

/-- Replace the function on the closed ball by its boundary envelope. -/
def ballEnvelope (c : Space 3) (r : ℝ) (f : Space 3 → ℝ) : Space 3 → ℝ :=
  (closedBall c r).piecewise (boundaryEnvelope (sphere c r) f) f

theorem ballEnvelope_properties {Ω : Set (Space 3)} (ho : IsOpen Ω)
    {f : Space 3 → ℝ} (hf : ConvexOn ℝ Ω f) {c : Space 3} {r : ℝ} (hr : 0 < r)
    (inc : closedBall c r ⊆ Ω) :
    ConvexOn ℝ Ω (ballEnvelope c r f) ∧ (∀ z, f z ≤ ballEnvelope c r f z) ∧
    EqOn (ballEnvelope c r f) f (ball c r)ᶜ ∧
    EqOn (ballEnvelope c r f) (boundaryEnvelope (sphere c r) (ballEnvelope c r f))
      (convexHull ℝ (sphere c r)) ∧
    volume {p : Space 3 | innerSL ℝ p ∈ subgradientImage Ω (ball c r) (ballEnvelope c r f)} = 0 := by
  let D := closedBall c r
  let S := sphere c r
  have hull : convexHull ℝ S = D := convexHull_sphere_eq_closedBall c hr.le
  have cont := (hf.continuousOn ho).mono (sphere_subset_closedBall.trans inc)
  have cv := hf.subset (hull.symm ▸ inc) (convex_convexHull ℝ S)
  have onD {z : Space 3} (hz : z ∈ D) : ballEnvelope c r f z = boundaryEnvelope S f z :=
    piecewise_eq_of_mem _ _ _ hz
  have onS : EqOn (ballEnvelope c r f) f S := fun z hz =>
    (onD (sphere_subset_closedBall hz)).trans (boundaryEnvelope_eq_on_boundary (isCompact_sphere c r) cont cv hz)
  have graphs : (fun z => (z,ballEnvelope c r f z)) '' S = (fun z => (z,f z)) '' S :=
    EqOn.image_eq fun z hz => congrArg (Prod.mk z) (onS hz)
  have same : boundaryEnvelope S (ballEnvelope c r f) = boundaryEnvelope S f := by
    unfold boundaryEnvelope boundaryGraphHull
    rw [graphs]
  have onH : EqOn (ballEnvelope c r f) (boundaryEnvelope S f) (convexHull ℝ S) := hull.symm ▸ @onD
  have zero := boundaryEnvelope_slopes_null (isCompact_sphere c r) (NormedSpace.sphere_nonempty.mpr hr.le)
    (show convexHull ℝ S ⊆ Ω by rw [hull]; exact inc) cont onH
  rw [hull] at zero
  change volume {p : Space 3 | innerSL ℝ p ∈ subgradientImage Ω (closedBall c r \ sphere c r)
    (ballEnvelope c r f)} = 0 at zero
  rw [closedBall_sdiff_sphere] at zero
  refine ⟨convexOn_patched_boundaryEnvelope ho hf c hr inc,?_,?_,same.symm ▸ onH,zero⟩
  · intro z
    by_cases hz : z ∈ D
    · rw [onD hz]
      exact le_boundaryEnvelope (isCompact_sphere c r) cont cv (fun _ _ => le_rfl) (hull.symm ▸ hz)
    · exact le_of_eq (piecewise_eq_of_notMem _ _ _ hz).symm
  · intro z hz
    by_cases h : z ∈ D
    · exact onS (le_antisymm h (not_lt.mp hz))
    · exact piecewise_eq_of_notMem _ _ _ h

/-- A supporting plane propagates to boundary contacts along a line if its
direction is flat at each interior point of the chord. -/
theorem mem_boundary_contact_hull_along_line {Ω : Set (Space 3)} (ho : IsOpen Ω)
    {f : Space 3 → ℝ} (hf : ConvexOn ℝ Ω f) {c x d : Space 3} {r : ℝ}
    (inc : closedBall c r ⊆ Ω) (hx : x ∈ ball c r) (nz : d ≠ 0)
    (ruled : ∀ t : ℝ, x+t • d ∈ ball c r → d ∈ flatDirectionsOn Ω f (x+t • d))
    {p : Space 3 →L[ℝ] ℝ} (hp : p ∈ subgradOn Ω f x) :
    x ∈ convexHull ℝ (sphere c r ∩ contactSet Ω f p) := by
  let D := closedBall c r
  let A := AffineSubspace.mk' x (ℝ ∙ d)
  let Z := (D ∩ (A : Set (Space 3))) ∩ contactSet Ω f p
  have inA {z : Space 3} : z ∈ A ↔ ∃ t : ℝ, t • d = z-x := Submodule.mem_span_singleton
  have compactContact (K : Set (Space 3)) (hk : IsCompact K) (inK : K ⊆ Ω) :
      IsCompact (K ∩ contactSet Ω f p) := by
    have closed := (compact_subgradOn_graph ho hk inK hf).isClosed.preimage
      (continuous_id.prodMk (continuous_const (y := p)))
    apply hk.of_isClosed_subset _ inter_subset_left
    have eq : K ∩ contactSet Ω f p = (fun z : Space 3 => (z,p)) ⁻¹'
        {a : Space 3 × (Space 3 →L[ℝ] ℝ) | a.1 ∈ K ∧ a.2 ∈ subgradOn Ω f a.1} := by
      ext z
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,inK h.1,h.2⟩⟩
    rwa [eq]
  have closedA : IsClosed (A : Set (Space 3)) :=
    (ℝ ∙ d).closed_of_finiteDimensional.preimage (continuous_id.sub (continuous_const (y := x)))
  have comp := compactContact (D ∩ A) ((isCompact_closedBall c r).inter_right closedA) (inter_subset_left.trans inc)
  have cv : Convex ℝ Z := ((convex_closedBall c r).inter A.convex).inter (convex_contactSet hf p)
  have anchor : x ∈ Z := ⟨⟨ball_subset_closedBall hx,AffineSubspace.self_mem_mk' ..⟩,
    inc (ball_subset_closedBall hx),hp⟩
  have ex : Z.extremePoints ℝ ⊆ sphere c r ∩ contactSet Ω f p := by
    intro z hz
    obtain ⟨⟨zd,za⟩,zc⟩ := hz.1
    refine ⟨(show dist z c ≤ r from zd).eq_or_lt.resolve_right (fun zi => ?_),zc⟩
    obtain ⟨s,hs⟩ := inA.mp za
    have eval : x+s • d = z := by rw [hs]; abel
    have germ := ruled s (eval ▸ zi)
    rw [eval,flatDirectionsOn_eq_lineGerms hf zc.1 zc.2] at germ
    change ∀ᶠ t : ℝ in 𝓝 0, z+t • d ∈ contactSet Ω f p at germ
    have path : Continuous (fun t : ℝ => z+t • d) := by fun_prop
    have stay := (path.tendsto 0) (by simpa using (isOpen_ball.mem_nhds (show z ∈ ball c r from zi)) :
      ball c r ∈ 𝓝 (z+(0:ℝ) • d))
    have whole : d ∈ lineGerms Z cv z hz.1 := by
      change ∀ᶠ t : ℝ in 𝓝 0, z+t • d ∈ Z
      filter_upwards [germ,stay] with t hc hb
      exact ⟨⟨ball_subset_closedBall hb,inA.mpr ⟨t+s,by rw [add_smul,hs]; abel⟩⟩,hc⟩
    obtain ⟨t,ht,a,b⟩ := (mem_lineGerms_iff Z cv z hz.1 d).mp whole
    have eq := hz.2 a b (show z ∈ openSegment ℝ (z+t • d) (z-t • d) from
      ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by module⟩)
    exact (smul_ne_zero ht.ne' nz) (add_eq_left.mp eq)
  have cg := compact_convexHull (compactContact (sphere c r) (isCompact_sphere c r)
    (sphere_subset_closedBall.trans inc))
  exact (closure_minimal (convexHull_mono ex) cg.isClosed)
    ((closure_convexHull_extremePoints comp cv).symm ▸ anchor)

private theorem ruling_step {i : Fin 3} {x d : Space 3} (h : graphRulingDirection i x d) (s : ℝ) :
    graphRulingDirection i (x+s • d) d := by
  unfold graphRulingDirection at *
  split at h <;> simp_all [PiLp.add_apply,PiLp.smul_apply]

/-- Equality on the ruled piece follows from its old flat directions alone. -/
theorem ballEnvelope_eq_on_piece {Ω P : Set (Space 3)} (ho : IsOpen Ω) {f : Space 3 → ℝ}
    (hf : ConvexOn ℝ Ω f) {c : Space 3} {r : ℝ} (hr : 0 < r) (inc : closedBall c r ⊆ Ω)
    (piece : ∀ x ∈ P, height x = 0) (adapt : ∀ x ∈ ball c r, height x = 0 → x ∈ P)
    (i : Fin 3) (flat : ∀ x ∈ P, ∀ d, graphRulingDirection i x d → d ∈ flatDirectionsOn Ω f x) :
    EqOn (ballEnvelope c r f) f P := by
  intro x hx
  by_cases hi : x ∈ ball c r
  · let d := if i=0 then xyz 0 1 (x 0) else xyz 1 0 (x 1)
    have dir : graphRulingDirection i x d := by by_cases h : i=0 <;> simp [d,graphRulingDirection,h]
    have nz : d ≠ 0 := by
      intro eq
      by_cases h : i=0
      · simpa [d,h] using congrArg (fun z : Space 3 => z 1) eq
      · simpa [d,h] using congrArg (fun z : Space 3 => z 0) eq
    obtain ⟨p,hp⟩ := subgradOn_nonempty ho hf (inc (ball_subset_closedBall hi))
    have contact := mem_boundary_contact_hull_along_line ho hf inc hi nz
      (fun s hs => flat _ (adapt _ hs (ruling_direction_stays_on_graph (piece x hx) dir s)) d
        (ruling_step dir s)) hp
    have hull := convexHull_sphere_eq_closedBall c hr.le
    have same := (envelope_eq_iff_mem_contact_hull (isCompact_sphere c r) (hull.symm ▸ inc) hf
      ((hf.continuousOn ho).mono (sphere_subset_closedBall.trans inc)) (hull.symm ▸ ball_subset_closedBall hi) hp).mpr contact
    exact (piecewise_eq_of_mem _ _ _ (ball_subset_closedBall hi)).trans same.symm
  · exact (ballEnvelope_properties ho hf hr inc).2.2.1 hi

end AFEquality.Parabolic
