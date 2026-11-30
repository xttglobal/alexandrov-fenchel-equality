/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledEnvelopeNormalForm
import AFEquality.RuledEnvelopeRulings
import AFEquality.RuledQuadricNullChart
import AFEquality.ChartLowerSupport

/-! Transport to the marked projective chart, re-centering, and the reduction
from failure of the three-entry local mass bound to the envelope argument. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter RuledQuadric Extrusion
open scoped Topology

/-- The source-side geometric information used from the oriented projective
normal form. The chart maps from the new coordinates back to the old ones. -/
structure MarkedRulingChart (Ω D : Set (Space 3)) (F : Fin 3 → Space 3 → ℝ)
    (M : Transformation) (b : ℝ) : Prop where
  radius : 0 < b
  positive_chart : ball 0 b ⊆ domain M
  image_in : MapsTo (chart M) (ball 0 b) D
  extreme : ∀ z ∈ ball 0 b, height z=0 → extremeOn Ω F (chart M z)
  ruling : ∀ i z, z ∈ ball 0 b → height z=0 → ∀ d,
    tangent M z d ∈ flatDirectionsOn Ω (F i) (chart M z) ↔ graphRulingDirection i z d

/-- Apply the projective flat, extreme and mixed-mass transport theorems
before choosing the round replacement ball. -/
theorem MarkedRulingChart.normalized_envelope {Ω D : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ}
    {M : Transformation} {b : ℝ} (chartData : MarkedRulingChart Ω D F M b)
    (alternative : NullExtremePairAlternative) (ho : IsOpen Ω) (hd : IsOpen D)
    (comp : IsCompact (closure D)) (inc : closure D ⊆ Ω) (hf : ∀ i, ConvexOn ℝ Ω (F i))
    (zero : mixedMongeAmpereMass Ω D F=0) :
    ∃ ρ w r : ℝ, NormalizedEnvelope (ball 0 b) (fun i => perspective M (F i)) ρ w r := by
  let V := ball (0 : Space 3) b
  let P := {z ∈ V | height z=0}
  let G i := perspective M (F i)
  have into := chartData.image_in.mono_right (subset_closure.trans inc)
  have convexG i := convexOn_perspective M (convex_ball 0 b) chartData.positive_chart into (hf i)
  have small : closedBall (0 : Space 3) (b/2) ⊆ V := closedBall_subset_ball (half_lt_self chartData.radius)
  have ne : D.Nonempty := ⟨_,chartData.image_in (mem_ball_self chartData.radius)⟩
  have inside := ball_subset_closedBall.trans small
  have null := perspective_null M ho isOpen_ball hd isOpen_ball (convex_ball 0 b) comp inc ne inside
    chartData.positive_chart into (chartData.image_in.mono_left inside) F hf zero
  have piece : RuledPiece V P G := by
    refine ⟨fun _ h => h.1,fun _ h => h.2,fun z hz => ?_,fun i z hz d => ?_⟩
    · exact (extreme_perspective_iff M isOpen_ball ho (convex_ball 0 b) (hf 0).1
        chartData.positive_chart into hz.1 F hf).mpr (chartData.extreme z hz.1 hz.2)
    · exact (flat_perspective_iff M isOpen_ball ho (convex_ball 0 b) chartData.positive_chart into
        hz.1 (hf i) d).trans (chartData.ruling i z hz.1 hz.2 d)
  exact normalized_envelope_of_centered_ruled_piece alternative isOpen_ball (half_pos chartData.radius)
    small convexG null piece chartData.radius (fun _ hz eq => ⟨hz,eq⟩)

/-- The shear transports the labelled ruling directions
exactly; its projective denominator is one everywhere. -/
theorem shear_graph_ruling (s t : ℝ) (i : Fin 3) (z d : Space 3) :
    graphRulingDirection i (chart (shear s t) z) (tangent (shear s t) z d) ↔
      graphRulingDirection i z d := by
  have tan : tangent (shear s t) z d = xyz (d 0) (d 1) (d 2-s*d 1-t*d 0) := by simp [tangent,shear]
  rw [tan,chart_shear]
  unfold graphRulingDirection
  split <;> simp only [xyz_first,xyz_second,xyz_third]
  all_goals constructor <;> rintro ⟨h,e⟩ <;> refine ⟨h,?_⟩ <;> simp only [h,mul_zero,sub_zero] at e ⊢ <;> linarith

/-- A point anywhere on a relatively open ruled graph patch supplies the
centered chart directly. The patch is transported before forming its envelopes. -/
theorem recentered_envelope {Ω D O P : Set (Space 3)} (alternative : NullExtremePairAlternative)
    (ho : IsOpen Ω) (hd : IsOpen D) (comp : IsCompact (closure D)) (inc : closure D ⊆ Ω)
    {F : Fin 3 → Space 3 → ℝ} (hf : ∀ i, ConvexOn ℝ Ω (F i)) (zero : mixedMongeAmpereMass Ω D F=0)
    (old : RuledPiece Ω P F) (op : IsOpen O) (sub : O ⊆ D)
    (neighborhood : ∀ x ∈ O, height x=0 → x ∈ P)
    {a : Space 3} (ha : a ∈ O) (level : height a=0) :
    let M := shear (-(a 0)) (-(a 1))
    ∃ b ρ w r : ℝ, chart M 0=a ∧ NormalizedEnvelope (ball 0 b) (fun i => F i ∘ chart M) ρ w r := by
  intro M
  have center : chart M 0=a := by
    simpa [M,chart_shear,gridPoint] using gridPoint_of_height_zero level
  have dom (z : Space 3) : z ∈ domain M := by change 0 < weight (shear _ _) z; simp
  have ct := (continuousOn_chart M (0 : Space 3) (dom 0)).continuousAt ((open_domain M).mem_nhds (dom 0))
  obtain ⟨b,bp,mapO⟩ := Metric.mem_nhds_iff.mp (ct.tendsto (center.symm ▸ op.mem_nhds ha))
  have toP {z : Space 3} (hz : z ∈ ball 0 b) (h : height z=0) : chart M z ∈ P :=
    neighborhood _ (mapO hz) ((height_shear _ _ _).trans h)
  have data : MarkedRulingChart Ω D F M b := ⟨bp,fun z _ => dom z,fun _ h => sub (mapO h),
    fun _ hz h => old.extreme _ (toP hz h),fun i z hz h d => (old.ruling i _ (toP hz h) _).trans
      (shear_graph_ruling _ _ i z d)⟩
  obtain ⟨ρ,w,r,env⟩ := data.normalized_envelope alternative ho hd comp inc hf zero
  have eq (i : Fin 3) : perspective M (F i) = F i ∘ chart M := by funext z; simp [perspective,M]
  exact ⟨b,ρ,w,r,center,by simpa only [eq] using env⟩

theorem mixedMass_permute {n : ℕ} (Ω D : Set (Space n)) (F : Fin n → Space n → ℝ) (σ : Equiv.Perm (Fin n)) :
    mixedMongeAmpereMass Ω D (F ∘ σ) = mixedMongeAmpereMass Ω D F := by
  unfold mixedMongeAmpereMass
  congr 1
  have eq := σ.finsetCongr.sum_comp (fun I : Finset (Fin n) =>
    (-1 : ℝ) ^ (n-I.card) * mongeAmpereMass Ω D (∑ i ∈ I,F i))
  simpa only [Equiv.finsetCongr_apply,Finset.card_map,Finset.sum_map,Equiv.coe_toEmbedding,Function.comp_apply] using eq

/-- The normalized-envelope construction, with the preceding no-gap/quadric
construction explicit. Its input describes only flat lines and extreme points
of the original family in source coordinates. All normalized-envelope
properties are constructed. -/
theorem normalized_envelope_of_failure (alternative : NullExtremePairAlternative)
    (geometry : ∀ (F : Fin 3 → Space 3 → ℝ), (∀ i, ConvexOn ℝ univ (F i)) →
      ∀ a ∈ functionExtremePoints F, ∀ R : ℝ, 0 < R → mixedMongeAmpereMass univ (ball a R) F=0 →
        ∃ (σ : Equiv.Perm (Fin 3)) (M : Transformation) (b : ℝ), MarkedRulingChart univ (ball a R) (F ∘ σ) M b)
    (fail : ¬ LocalMassLower 3) :
    ∃ (Ω : Set (Space 3)) (G : Fin 3 → Space 3 → ℝ) (ρ w r : ℝ), NormalizedEnvelope Ω G ρ w r := by
  classical
  unfold LocalMassLower at fail
  push Not at fail
  obtain ⟨F,hf,a,ext,R,rp,nonpos⟩ := fail
  have cl := closure_ball_subset_closedBall (x := a) (ε := R)
  have comp := (isCompact_closedBall a R).of_isClosed_subset isClosed_closure cl
  have nn := (mixedMass_nonneg_and_mono isOpen_univ isOpen_ball ⟨a,mem_ball_self rp⟩ comp
    (subset_univ _) isOpen_ball (Subset.rfl : ball a R ⊆ ball a R) F hf).1
  have zero := nonpos.antisymm nn
  obtain ⟨σ,M,b,chartData⟩ := geometry F hf a ext R rp zero
  have reorder := (mixedMass_permute univ (ball a R) F σ).trans zero
  obtain ⟨ρ,w,r,norm⟩ := chartData.normalized_envelope alternative isOpen_univ isOpen_ball comp (subset_univ _)
    (fun i => hf (σ i)) reorder
  exact ⟨_,_,ρ,w,r,norm⟩

end AFEquality.Parabolic
