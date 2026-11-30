/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapChords

/-! The limiting line of affine chords through the piece is the
prescribed ruling. Combining compactness of unit directions with the
closed-ball chord calculation yields convergence of the chords. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric
open scoped Topology RealInnerProductSpace

def pieceRulingVector (i : Fin 3) (x : Space 3) :=
  if i=0 then xyz 0 1 (x 0) else xyz 1 0 (x 1)

def pieceRulingChord (R : ℝ) (i : Fin 3) (x : Space 3) : Set (Space 3) :=
  {y ∈ closedBall (0 : Space 3) R | ∃ t : ℝ, y = x+t • pieceRulingVector i x}

private theorem direction_multiple {x d : Space 3} {i : Fin 3} (h : graphRulingDirection i x d) :
    ∃ a : ℝ, d=a • pieceRulingVector i x := by
  by_cases odd : i=0
  · have flat : d 0=0 ∧ d 2=x 0*d 1 := by simpa [graphRulingDirection,odd] using h
    refine ⟨d 1,?_⟩
    ext j
    fin_cases j <;> simp [pieceRulingVector,odd,PiLp.smul_apply,flat.1,flat.2,mul_comm]
  · have flat : d 1=0 ∧ d 2=x 1*d 0 := by simpa [graphRulingDirection,odd] using h
    refine ⟨d 0,?_⟩
    ext j
    fin_cases j <;> simp [pieceRulingVector,odd,PiLp.smul_apply,flat.1,flat.2,mul_comm]

theorem ballLineChord_eq_pieceRulingChord {x : Space 3} (R : ℝ) (i : Fin 3) (v : Sphere 3)
    (h : graphRulingDirection i x v.val) : ballLineChord R x v = pieceRulingChord R i x := by
  obtain ⟨a,rep⟩ := direction_multiple h
  have ne : a ≠ 0 := by
    intro az
    have unit := mem_sphere_zero_iff_norm.mp v.property
    simp [rep,az] at unit
  ext y
  constructor
  · rintro ⟨inside,t,rfl⟩
    exact ⟨inside,t*a,by rw [rep,smul_smul]⟩
  · rintro ⟨inside,t,rfl⟩
    exact ⟨inside,t/a,by rw [rep,smul_smul,div_mul_cancel₀ _ ne]⟩

/-- A limit of affine chord directions is a flat direction on
the open convexity domain at an interior limit point. -/
theorem flat_direction_of_chord_limit {N : Set (Space 3)} (op : IsOpen N) {F : Space 3 → ℝ}
    (cont : ContinuousOn F N) {X : ℕ → Space 3} {x : Space 3} {V : ℕ → Sphere 3} {v : Sphere 3}
    (cx : Tendsto X atTop (𝓝 x)) (cv : Tendsto V atTop (𝓝 v)) (inside : x ∈ N)
    (aff : ∀ n, ∃ a b : ℝ, ∀ t, X n+t • (V n).val ∈ N → F (X n+t • (V n).val)=a*t+b) :
    v.val ∈ flatDirectionsOn N F x := by
  have near (f : ℝ → Space 3) (c : Continuous f) (at₀ : f 0=x) : ∀ᶠ t in 𝓝 (0:ℝ), f t ∈ N :=
    (c.tendsto 0) (at₀ ▸ op.mem_nhds inside)
  have hp := near (fun t => x+t • v.val) (by fun_prop) (by simp)
  have hm := near (fun t => x-t • v.val) (by fun_prop) (by simp)
  obtain ⟨t,⟨pos,neg⟩,tp⟩ := (((hp.and hm).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t)).exists
  refine ⟨t,tp,pos,neg,?_⟩
  have cd := continuous_subtype_val.continuousAt.tendsto.comp cv
  have plus := cx.add (cd.const_smul t)
  have minus := cx.sub (cd.const_smul t)
  have eval {z : Space 3} (hz : z ∈ N) : ContinuousAt F z :=
    (cont z hz).continuousAt (op.mem_nhds hz)
  apply tendsto_nhds_unique_of_eventuallyEq (((eval pos).tendsto.comp plus).add ((eval neg).tendsto.comp minus))
    (((eval inside).tendsto.comp cx).const_mul 2)
  filter_upwards [plus (op.mem_nhds pos),minus (op.mem_nhds neg),cx (op.mem_nhds inside)] with n pn mn xn
  obtain ⟨a,b,line⟩ := aff n
  change X n-t • (V n).val ∈ N at mn
  have fp := line t pn
  have fm := line (-t) (by simpa only [neg_smul,← sub_eq_add_neg] using mn)
  have f₀ := line 0 (by simpa using xn)
  simp only [neg_smul,← sub_eq_add_neg] at fm
  simp only [zero_smul,add_zero,mul_zero,zero_add] at f₀
  change F (X n+t • (V n).val)+F (X n-t • (V n).val)=2*F (X n)
  rw [fp,fm,f₀]
  ring

/-- A line of affinity that meets the interior piece is
the prescribed ruling there, so all of its points lie on the quadric. -/
theorem affine_line_through_piece {N : Set (Space 3)} (op : IsOpen N) {F : Space 3 → ℝ}
    (cont : ContinuousOn F N) {x : Space 3} (inside : x ∈ N) (level : height x=0) (i : Fin 3)
    (flat : ∀ d ∈ flatDirectionsOn N F x, graphRulingDirection i x d) (v : Sphere 3)
    (aff : ∃ a b : ℝ, ∀ t, x+t • v.val ∈ N → F (x+t • v.val)=a*t+b) :
    graphRulingDirection i x v.val ∧ ∀ t : ℝ, height (x+t • v.val)=0 := by
  have d := flat v.val (flat_direction_of_chord_limit (X:=fun _ => x) (V:=fun _ => v)
    op cont tendsto_const_nhds tendsto_const_nhds inside (fun _ => aff))
  exact ⟨d,ruling_direction_stays_on_graph level d⟩

/-- The closed chords of the extreme-point flat lines
converge to the closed chord of the ruling prescribed at the piece. -/
theorem affine_chords_tendsto_piece_ruling {R : ℝ} {F : Space 3 → ℝ} {X : ℕ → Space 3}
    {x : Space 3} (cont : ContinuousOn F (ball 0 R)) (cx : Tendsto X atTop (𝓝 x))
    (inside : x ∈ ball (0 : Space 3) R) (seq : ∀ n, X n ∈ ball (0 : Space 3) R)
    (i : Fin 3) (flat : ∀ d ∈ flatDirectionsOn (ball 0 R) F x, graphRulingDirection i x d)
    (V : ℕ → Sphere 3) (aff : ∀ n, ∃ a b : ℝ, ∀ t, X n+t • (V n).val ∈ ball 0 R →
      F (X n+t • (V n).val)=a*t+b) :
    Tendsto (fun n => hausdorffDist (ballLineChord R (X n) (V n)) (pieceRulingChord R i x)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε positive
  by_contra failure
  obtain ⟨k,mk,bad⟩ := extraction_of_frequently_atTop (not_eventually.mp failure)
  obtain ⟨v,_,l,ml,cv⟩ := (isCompact_univ : IsCompact (univ : Set (Sphere 3))).tendsto_subseq
    (x := fun n => V (k n)) (fun _ => mem_univ _)
  let m := k ∘ l
  have xc := cx.comp ((mk.comp ml).tendsto_atTop)
  have vc : Tendsto (V ∘ m) atTop (𝓝 v) := cv
  have direction := flat _ (flat_direction_of_chord_limit isOpen_ball cont xc vc inside (fun n => aff (m n)))
  have bound := tendsto_ball_line_chords (fun n => seq (m n)) inside xc vc
  rw [ballLineChord_eq_pieceRulingChord R i v direction] at bound
  obtain ⟨n,ok⟩ := (Metric.tendsto_nhds.mp bound ε positive).exists
  exact bad (l n) ok

end AFEquality.Parabolic
