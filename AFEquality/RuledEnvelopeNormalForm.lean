/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledEnvelopeConfiguration
import AFEquality.NormalFormLocalPair

/-! Normalization with the old fixed pair throughout the domain ball and the
new fixed pair locally at each marked point. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric RuledQuadric
open scoped Classical

/-- The open rectangular piece of the graph in normalized coordinates. -/
def openGridSquare (w : ℝ) : Set (Space 3) := {x | height x=0 ∧ |x 0| < w ∧ |x 1| < w}

theorem gridPoint_of_height_zero {x : Space 3} (h : height x=0) : gridPoint (x 0) (x 1) = x := by
  have e := sub_eq_zero.mp h
  ext j
  fin_cases j <;> simp [gridPoint,e]

private theorem ball_graph_in_grid {w : ℝ} {z : Space 3} (hz : z ∈ ball 0 w) (level : height z=0) :
    z ∈ openGridSquare w := by
  have coord (j : Fin 3) : |z j| < w :=
    (show |z j| ≤ ‖z‖ from PiLp.norm_apply_le z j).trans_lt (mem_ball_zero_iff.mp hz)
  exact ⟨level,coord 0,coord 1⟩

abbrev entryFlatSpan (Ω : Set (Space 3)) (F : Fin 3 → Space 3 → ℝ) (i : Fin 3) (x : Space 3) :=
  Submodule.span ℝ (flatDirectionsOn Ω (F i) x)

def fixedDoublePair (Ω : Set (Space 3)) (F : Fin 3 → Space 3 → ℝ) (x : Space 3) : Prop :=
  entryFlatSpan Ω F 1 x = entryFlatSpan Ω F 2 x ∧ entryFlatSpan Ω F 0 x ≠ entryFlatSpan Ω F 1 x

/-- The pointwise exclusion of three distinct flat lines.
The local constancy of the pair is deduced below. -/
def NullExtremePairAlternative : Prop :=
  ∀ (Ω : Set (Space 3)), IsOpen Ω → ∀ (F : Fin 3 → Space 3 → ℝ), (∀ i, ConvexOn ℝ Ω (F i)) →
    ∀ (a : Space 3) (b : ℝ), 0 < b → closedBall a b ⊆ Ω → mixedMongeAmpereMass Ω (ball a b) F=0 →
    ∀ x ∈ ball a (b/2), extremeOn Ω F x →
      entryFlatSpan Ω F 0 x = entryFlatSpan Ω F 1 x ∨ entryFlatSpan Ω F 0 x = entryFlatSpan Ω F 2 x ∨
      entryFlatSpan Ω F 1 x = entryFlatSpan Ω F 2 x

private theorem RuledPiece.odd_distinct {Ω P : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ}
    (piece : RuledPiece Ω P F) (ho : IsOpen Ω) (hf : ∀ i, ConvexOn ℝ Ω (F i)) {x : Space 3} (hx : x ∈ P)
    {j : Fin 3} (hj : j ≠ 0) : entryFlatSpan Ω F 0 x ≠ entryFlatSpan Ω F j x := by
  obtain ⟨p,hp⟩ := subgradOn_nonempty ho (hf j) (piece.inside hx)
  let d := xyz 0 1 (x 0)
  have hd : d ∈ flatDirectionsOn Ω (F 0) x := (piece.ruling 0 x hx d).mpr (by simp [d,graphRulingDirection])
  intro eq
  have mem : d ∈ entryFlatSpan Ω F j x := eq ▸ Submodule.subset_span hd
  have localDir : d ∈ flatDirectionsOn Ω (F j) x := by
    unfold entryFlatSpan at mem
    rw [flatDirectionsOn_eq_lineGerms (hf j) (piece.inside hx) hp,Submodule.span_eq] at mem
    rwa [flatDirectionsOn_eq_lineGerms (hf j) (piece.inside hx) hp]
  simpa [d,graphRulingDirection,hj] using (piece.ruling j x hx d).mp localDir

private theorem RuledPiece.pair_near {Ω P : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ}
    (piece : RuledPiece Ω P F) (alternative : NullExtremePairAlternative) (ho : IsOpen Ω)
    (hf : ∀ i, ConvexOn ℝ Ω (F i)) {a : Space 3} (ha : a ∈ P) {b : ℝ} (hb : 0 < b)
    (inc : closedBall a b ⊆ Ω) (zero : mixedMongeAmpereMass Ω (ball a b) F=0) :
    ∃ t : ℝ, 0 < t ∧ t ≤ b/4 ∧ ∀ x ∈ ball a t, extremeOn Ω F x → fixedDoublePair Ω F x :=
  fixed_pair_on_null_ball (Equiv.refl _) ho a hb inc F hf zero (piece.extreme a ha)
    (alternative Ω ho F hf a b hb inc zero) (piece.odd_distinct ho hf ha (by decide : (1:Fin 3)≠0))
    (piece.odd_distinct ho hf ha (by decide : (2:Fin 3)≠0))

/-- The properties of a normalized envelope. The second pair assertion
uses the extreme set of the patched tuple, and is local at each point of
the selected piece. -/
structure NormalizedEnvelope (Ω : Set (Space 3)) (F : Fin 3 → Space 3 → ℝ) (R w r : ℝ) : Prop where
  open_domain : IsOpen Ω
  domain_room : closedBall 0 R ⊆ Ω
  grid_positive : 0 < w
  original_convex : ∀ i, ConvexOn ℝ Ω (F i)
  original_null : mixedMongeAmpereMass Ω (ball 0 R) F=0
  original_piece : RuledPiece Ω (openGridSquare w) F
  centered : CenteredEnvelope Ω (openGridSquare w) F R r
  original_pair : ∀ x ∈ ball 0 R, extremeOn Ω F x → fixedDoublePair Ω F x
  envelope_pair : ∀ a ∈ openGridSquare w, ∃ t : ℝ, 0 < t ∧ ball a t ⊆ ball 0 R ∧
    ∀ x ∈ ball a t, extremeOn Ω (fun i => ballEnvelope 0 r (F i)) x →
      fixedDoublePair Ω (fun i => ballEnvelope 0 r (F i)) x

theorem normalized_envelope_of_centered_ruled_piece (alternative : NullExtremePairAlternative)
    {Ω P : Set (Space 3)} (ho : IsOpen Ω) {R : ℝ} (hR : 0 < R) (inc : closedBall 0 R ⊆ Ω)
    {F : Fin 3 → Space 3 → ℝ} (hf : ∀ i, ConvexOn ℝ Ω (F i))
    (zero : mixedMongeAmpereMass Ω (ball 0 R) F=0) (old : RuledPiece Ω P F)
    {ε : ℝ} (pos : 0 < ε) (near : ∀ x ∈ ball 0 ε, height x=0 → x ∈ P) :
    ∃ ρ w r : ℝ, NormalizedEnvelope Ω F ρ w r := by
  have origin := near 0 (mem_ball_self pos) (by simp [height])
  obtain ⟨ρ,rhop,rhoR,oldPair⟩ := old.pair_near alternative ho hf origin hR inc zero
  have small : ρ ≤ R := by linarith
  have domain : closedBall (0 : Space 3) ρ ⊆ Ω := (closedBall_subset_closedBall small).trans inc
  have cl := closure_ball_subset_closedBall (x := (0 : Space 3)) (ε := R)
  have comp := (isCompact_closedBall (0 : Space 3) R).of_isClosed_subset isClosed_closure cl
  have mass := mixedMass_nonneg_and_mono ho isOpen_ball ⟨0,mem_ball_self hR⟩ comp (cl.trans inc)
    isOpen_ball (ball_subset_ball small) F hf
  have null := mass.2.trans_eq zero |>.antisymm mass.1
  let s := min ε (ρ/4)
  have sp : 0 < s := lt_min pos (by positivity)
  obtain ⟨w,wp,grid⟩ := grid_square isOpen_ball (mem_ball_self sp : (0 : Space 3) ∈ ball 0 s)
  have inSmall {x : Space 3} (h : x ∈ openGridSquare w) : x ∈ ball 0 s :=
    gridPoint_of_height_zero h.1 ▸ grid _ _ h.2.1 h.2.2
  have psub : openGridSquare w ⊆ P := fun x hx => near x (ball_subset_ball (min_le_left ..) (inSmall hx)) hx.1
  have piece : RuledPiece Ω (openGridSquare w) F :=
    ⟨psub.trans old.inside,fun _ h => h.1,fun x h => old.extreme x (psub h),fun i x h => old.ruling i x (psub h)⟩
  have within : openGridSquare w ⊆ ball (0 : Space 3) (ρ/4) := fun _ h =>
    ball_subset_ball (min_le_right ..) (inSmall h)
  obtain ⟨r,env⟩ := centered_envelope_of_ruled_piece ho rhop domain hf null piece within wp
    (fun _ hx => ball_graph_in_grid hx)
  refine ⟨ρ,w,r,ho,domain,wp,hf,null,piece,env,oldPair,?_⟩
  intro a ha
  have da : a ∈ ball (0 : Space 3) ρ := ball_subset_ball (by linarith : ρ/4 ≤ ρ) (within ha)
  obtain ⟨b,bp,bD⟩ := isOpen_iff.mp isOpen_ball a da
  have room : closedBall a (b/2) ⊆ ball (0 : Space 3) ρ := (closedBall_subset_ball (half_lt_self bp)).trans bD
  have z := env.replacement.null _ (ball_subset_closedBall.trans room) isOpen_ball
  obtain ⟨t,tp,tb,stable⟩ := env.replacement.ruled.pair_near alternative ho env.replacement.convex ha
    (half_pos bp) (room.trans (ball_subset_closedBall.trans domain)) z
  exact ⟨t,tp,(ball_subset_ball (by linarith : t ≤ b)).trans bD,stable⟩

end AFEquality.Parabolic
