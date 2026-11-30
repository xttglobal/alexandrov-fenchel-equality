/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledEnvelopeOrientation
import AFEquality.RuledQuadricChart

/-! The projective input to the normalized-envelope construction is a
source quadric of extreme points containing the flat line germs. Neither
its coordinate rulings nor the odd entry have to be specified. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric RuledQuadric Extrusion
open scoped Topology Classical

/-- The unnormalized quadric patch of extreme points. All assertions
concern the source functions, tested in the original coordinates. -/
structure ExtremeQuadricPatch (Ω D : Set (Space 3)) (F : Fin 3 → Space 3 → ℝ)
    (A : Transformation) (O : Set (Space 3)) (a : Space 3) : Prop where
  open_patch : IsOpen O
  inside : O ⊆ D
  marked : a ∈ O
  quadric : splitForm (A (a,1))=0
  extreme : ∀ z ∈ O, splitForm (A (z,1))=0 → extremeOn Ω F z
  flat_lines : ∀ z ∈ O, splitForm (A (z,1))=0 → ∀ i d, d ∈ flatDirectionsOn Ω (F i) z →
    ∀ᶠ t : ℝ in 𝓝 0, splitForm (A (z+t • d,1))=0

private theorem extreme_reorder {Ω : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ} {x : Space 3}
    (ext : extremeOn Ω F x) (σ : Equiv.Perm (Fin 3)) : extremeOn Ω (F ∘ σ) x := by
  intro I hi
  have mapped := ext (I.map σ.toEmbedding) hi.map
  rw [Finset.sum_map I σ.toEmbedding F,Finset.card_map] at mapped
  exact mapped

private theorem swapRulings_chart (x : Space 3) : chart swapRulings x=swapHorizontal x := by
  ext j
  fin_cases j <;> simp [chart,weight,swapRulings,swap_coord]

private theorem swapRulings_tangent (x d : Space 3) : tangent swapRulings x d=swapHorizontal d := by
  ext j
  fin_cases j <;> simp [tangent,swapRulings,swap_coord]

/-- Produce an envelope on a centered round ball from a source patch on a
split projective quadric, including a one-sheeted hyperboloid. -/
theorem ExtremeQuadricPatch.normalized_envelope {Ω D O : Set (Space 3)}
    {F : Fin 3 → Space 3 → ℝ} {A : Transformation} {a : Space 3} (patch : ExtremeQuadricPatch Ω D F A O a)
    (alternative : NullExtremePairAlternative) (ho : IsOpen Ω) (hd : IsOpen D)
    (comp : IsCompact (closure D)) (inc : closure D ⊆ Ω) (hf : ∀ i, ConvexOn ℝ Ω (F i))
    (zero : mixedMongeAmpereMass Ω D F=0) :
    ∃ (M : Transformation) (σ : Equiv.Perm (Fin 3)) (swap : Bool) (b ρ w r : ℝ), chart M 0=a ∧
      NormalizedEnvelope (ball 0 b)
        (fun i => if swap then perspective M (F (σ i)) ∘ swapHorizontal else perspective M (F (σ i))) ρ w r := by
  obtain ⟨L,B,_,Bp,_,center,den,pos,toO,cG,_,ex,eq,_⟩ := normal_form_on_extreme_quadric ho hd comp inc
    patch.open_patch patch.inside F hf zero A a patch.marked patch.quadric patch.extreme
  let M := L.symm
  let V := ball (0 : Space 3) B
  let G (i : Fin 3) := perspective M (F i)
  let R := B/2
  have Rp : 0<R := half_pos Bp
  have closed : closedBall (0 : Space 3) R ⊆ V := closedBall_subset_ball (half_lt_self Bp)
  have inside := ball_subset_closedBall.trans closed
  have intoD := toO.mono_right patch.inside
  have intoΩ := intoD.mono_right (subset_closure.trans inc)
  have null := perspective_null M ho isOpen_ball hd isOpen_ball (convex_ball 0 B) comp inc
    ⟨_,patch.inside patch.marked⟩ inside pos intoΩ (intoD.mono_left inside) F hf zero
  have atA : chart M 0=a := by
    rw [← center]
    exact chart_inverse L (by rw [den]; norm_num)
  have graphExtreme {z : Space 3} (zv : z ∈ V) (h : height z=0) : extremeOn V G z :=
    (ex z zv).mpr (patch.extreme _ (toO zv) ((eq z zv).mp h))
  have origin := graphExtreme (mem_ball_self Bp) (show height 0=0 by simp [height])
  obtain ⟨σ,t,tp,_,pair⟩ := fixed_pair_of_exclusion isOpen_ball 0 Rp closed G cG null origin (by
    intro x hx he
    rcases alternative V isOpen_ball G cG 0 R Rp closed null x hx he with h|h|h
    · exact ⟨0,1,by decide,h⟩
    · exact ⟨0,2,by decide,h⟩
    · exact ⟨1,2,by decide,h⟩)
  let H := G ∘ σ
  have hH i : ConvexOn ℝ V (H i) := cG (σ i)
  have nullH := (mixedMass_permute V (ball 0 R) G σ).trans null
  have extH {z : Space 3} (zv : z ∈ V) (h : height z=0) : extremeOn V H z :=
    extreme_reorder (graphExtreme zv h) σ
  have germs (i : Fin 3) (z : Space 3) (hz : z ∈ ball 0 R) (lev : height z=0) (d : Space 3)
      (flat : d ∈ flatDirectionsOn V (H i) z) : ∀ᶠ t : ℝ in 𝓝 0, height (z+t • d)=0 := by
    have zv := inside hz
    have old := (flat_perspective_iff M isOpen_ball ho (convex_ball 0 B) pos intoΩ zv (hf (σ i)) d).mp flat
    have line := patch.flat_lines _ (toO zv) ((eq z zv).mp lev) (σ i) _ old
    have cont : Continuous (fun t : ℝ => z+t • d) := by fun_prop
    have within : ∀ᶠ t : ℝ in 𝓝 0, z+t • d ∈ V := (cont.tendsto 0) (by simpa using isOpen_ball.mem_nhds zv)
    have nz : weight M (z+(0:ℝ) • d) ≠ 0 := by simpa using (ne_of_gt (pos zv))
    have scale : ContinuousAt (fun t : ℝ => t/weight M (z+t • d)) 0 :=
      continuousAt_id.div ((continuous_weight M).comp cont).continuousAt nz
    have reach : Tendsto (fun t : ℝ => t/weight M (z+t • d)) (𝓝 0) (𝓝 0) := by simpa using scale.tendsto
    filter_upwards [within,reach line] with t ht h
    apply (eq _ ht).mpr
    change splitForm (A (chart M (z+t • d),1))=0
    rw [chart_line M (pos zv) d (pos ht)]
    exact h
  obtain ⟨h,ε,ep,er,axes⟩ := labelled_axes_of_graph_germs isOpen_ball hH Rp closed nullH
    (fun _ hz => extH (inside hz)) germs (pair 0 (mem_ball_self tp) origin)
  have small := (ball_subset_ball er).trans inside
  cases h with
  | true =>
    let P := {z ∈ ball (0 : Space 3) ε | height z=0}
    have piece : RuledPiece V P H := ⟨fun _ h => small h.1,fun _ h => h.2,fun _ h => extH (small h.1) h.2,
      fun i z h d => by by_cases odd : i=0 <;> simpa [graphRulingDirection,odd] using axes z h.1 h.2 i d⟩
    obtain ⟨ρ,w,r,env⟩ := normalized_envelope_of_centered_ruled_piece alternative isOpen_ball Rp closed
      hH nullH piece ep (fun _ hz lev => ⟨hz,lev⟩)
    exact ⟨M,σ,false,B,ρ,w,r,atA,env⟩
  | false =>
    have swMem {z : Space 3} (hz : z ∈ ball 0 ε) : swapHorizontal z ∈ ball 0 ε := by
      simpa [mem_ball_zero_iff] using hz
    have data : MarkedRulingChart V (ball 0 R) H swapRulings ε := by
      refine ⟨ep,fun x _ => by change 0 < weight swapRulings x; simp [weight,swapRulings],?_,?_,?_⟩
      · intro x hx
        rw [swapRulings_chart]
        exact ball_subset_ball er (swMem hx)
      · intro z hz lev
        apply extH ((swapRulings_chart z).symm ▸ small (swMem hz))
        exact (swapRulings_height z).trans lev
      · intro i z hz lev d
        have l := (swapRulings_height z).trans lev
        rw [swapRulings_chart] at l
        rw [swapRulings_chart,swapRulings_tangent,axes _ (swMem hz) l i _]
        by_cases odd : i=0 <;> simp [graphRulingDirection,odd,swap_coord]
    have cl := closure_ball_subset_closedBall (x := (0 : Space 3)) (ε := R)
    have compact := (isCompact_closedBall (0 : Space 3) R).of_isClosed_subset isClosed_closure cl
    obtain ⟨ρ,w,r,env⟩ := data.normalized_envelope alternative isOpen_ball isOpen_ball compact
      (cl.trans closed) hH nullH
    have same (i : Fin 3) : perspective swapRulings (H i)=perspective M (F (σ i)) ∘ swapHorizontal := by
      funext z
      rw [perspective,swapRulings_chart]
      simp [weight,swapRulings,H,G]
    exact ⟨M,σ,true,ε,ρ,w,r,atA,by simpa only [same,ite_true] using env⟩

/-- Failure reduction with only the unnormalized, unmarked-family quadric
conclusion of the preceding sections and their pointwise pair exclusion as
inputs. -/
theorem normalized_envelope_of_failure_on_quadric (alternative : NullExtremePairAlternative)
    (geometry : ∀ (F : Fin 3 → Space 3 → ℝ), (∀ i, ConvexOn ℝ univ (F i)) →
      ∀ a ∈ functionExtremePoints F, ∀ R : ℝ, 0<R → mixedMongeAmpereMass univ (ball a R) F=0 →
        ∃ A O z, ExtremeQuadricPatch univ (ball a R) F A O z) (fail : ¬ LocalMassLower 3) :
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
  obtain ⟨A,O,z,patch⟩ := geometry F hf a ext R rp zero
  obtain ⟨M,σ,swap,b,ρ,w,r,_,env⟩ := patch.normalized_envelope alternative isOpen_univ isOpen_ball
    comp (subset_univ _) hf zero
  exact ⟨_,_,ρ,w,r,env⟩

end AFEquality.Parabolic
