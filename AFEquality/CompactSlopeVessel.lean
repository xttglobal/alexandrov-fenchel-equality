/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MixedHessianFlux
import AFEquality.Subgradients

/-! The compact-slope vessel is a contact set of a finite convex function obtained by taking the maximum of the corresponding supporting affine functions. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set MeasureTheory
variable {n : ℕ} {Ω : Set (Space n)} {C : Set (Space n)} {φ : Space n → ℝ}
variable {P : Set (Space n →L[ℝ] ℝ)}

def slopeGraph (Ω C : Set (Space n)) (φ : Space n → ℝ) (P : Set (Space n →L[ℝ] ℝ)) :=
  {z : Space n × (Space n →L[ℝ] ℝ) | z.1 ∈ C ∧ z.2 ∈ subgradOn Ω φ z.1 ∧ z.2 ∈ P}

theorem compact_slopeGraph (op : IsOpen Ω) (compact : IsCompact C) (inc : C ⊆ Ω)
    (cv : ConvexOn ℝ Ω φ) (hp : IsCompact P) : IsCompact (slopeGraph Ω C φ P) := by
  have h := (compact_subgradOn_graph op compact inc cv).inter_right (hp.isClosed.preimage continuous_snd)
  convert h using 1
  ext z
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _
  tauto

theorem compact_slopeHit (op : IsOpen Ω) (compact : IsCompact C) (inc : C ⊆ Ω)
    (cv : ConvexOn ℝ Ω φ) (hp : IsCompact P) : IsCompact (C ∩ slopeHit Ω φ P) := by
  have e : C ∩ slopeHit Ω φ P = Prod.fst '' slopeGraph Ω C φ P := by
    ext x
    constructor
    · rintro ⟨hx,_,p,pg,pP⟩
      exact ⟨(x,p),⟨hx,pg,pP⟩,rfl⟩
    · rintro ⟨⟨y,p⟩,⟨hy,pg,pP⟩,rfl⟩
      exact ⟨hy,inc hy,p,pg,pP⟩
  rw [e]
  exact (compact_slopeGraph op compact inc cv hp).image continuous_fst

theorem open_slopeHit_complement (op : IsOpen Ω) (cv : ConvexOn ℝ Ω φ) (hp : IsCompact P) :
    IsOpen (Ω \ slopeHit Ω φ P) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨r,rpos,rinc⟩ := Metric.isOpen_iff.mp op x hx.1
  let C := Metric.closedBall x (r/2)
  have incl : C ⊆ Ω := (Metric.closedBall_subset_ball (by linarith : r/2 < r)).trans rinc
  have hK := compact_slopeHit op (isCompact_closedBall x (r/2)) incl cv hp
  let V := Metric.ball x (r/2) ∩ (C ∩ slopeHit Ω φ P)ᶜ
  refine ⟨V,?_,Metric.isOpen_ball.inter hK.isClosed.isOpen_compl,⟨Metric.mem_ball_self (half_pos rpos),fun z => hx.2 z.2⟩⟩
  intro y hy
  have hC : y ∈ C := Metric.ball_subset_closedBall hy.1
  exact ⟨incl hC,fun hit => hy.2 ⟨hC,hit⟩⟩

theorem measurable_slopeHit (op : IsOpen Ω) (cv : ConvexOn ℝ Ω φ) (hp : IsCompact P) :
    MeasurableSet (slopeHit Ω φ P) := by
  have sub : slopeHit Ω φ P ⊆ Ω := fun _ h => h.1
  have e : slopeHit Ω φ P = Ω \ (Ω \ slopeHit Ω φ P) := by
    ext x
    constructor
    · intro h; exact ⟨sub h,fun k => k.2 h⟩
    · intro h; by_contra n; exact h.2 ⟨h.1,n⟩
  rw [e]
  exact op.measurableSet.diff (open_slopeHit_complement op cv hp).measurableSet

private def affineSlope (φ : Space n → ℝ) (x : Space n) (z : Space n × (Space n →L[ℝ] ℝ)) :=
  φ z.1 + z.2 (x-z.1)

theorem exists_compact_slope_envelope (op : IsOpen Ω) (compact : IsCompact C) (inc : C ⊆ Ω)
    (cv : ConvexOn ℝ Ω φ) (hp : IsCompact P) (ne : (C ∩ slopeHit Ω φ P).Nonempty) :
    ∃ g : Space n → ℝ, ConvexOn ℝ univ g ∧ (∀ x ∈ Ω, g x ≤ φ x) ∧
      (∀ x ∈ C, g x = φ x ↔ x ∈ slopeHit Ω φ P) := by
  let G := slopeGraph Ω C φ P
  have comp : IsCompact G := compact_slopeGraph op compact inc cv hp
  have nonempty : G.Nonempty := by
    obtain ⟨x,cx,_,p,pg,pP⟩ := ne
    exact ⟨(x,p),cx,pg,pP⟩
  have cont (x : Space n) : ContinuousOn (affineSlope φ x) G := by
    have cφ : ContinuousOn φ Ω := cv.continuousOn op
    have sub : MapsTo Prod.fst G Ω := fun z hz => inc hz.1
    exact (cφ.comp continuous_fst.continuousOn sub).add
      (continuous_snd.clm_apply (continuous_const.sub continuous_fst)).continuousOn
  choose z hz most using fun x => comp.exists_isMaxOn nonempty (cont x)
  let g := fun x => affineSlope φ x (z x)
  have dom (x) (y) (hy : y ∈ G) : affineSlope φ x y ≤ g x := most x hy
  have upper (x) (hx : x ∈ Ω) : g x ≤ φ x := (hz x).2.1 x hx
  refine ⟨g,⟨convex_univ,?_⟩,upper,?_⟩
  · intro x _ y _ a b ha hb ab
    let t := z (a • x+b • y)
    calc
      _ = a*(affineSlope φ x t)+b*(affineSlope φ y t) := by
        change φ t.1 + t.2 (a • x + b • y - t.1) = _
        simp only [affineSlope,map_sub,map_add,map_smul,smul_eq_mul]
        nlinarith only [congrArg (fun q : ℝ => q*(φ t.1-t.2 t.1)) ab]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (dom x t (hz _)) ha) (mul_le_mul_of_nonneg_left (dom y t (hz _)) hb)
  · intro x cx
    constructor
    · intro eq
      let t := z x
      refine ⟨inc cx,t.2,?_,(hz x).2.2⟩
      intro y hy
      have atX : φ t.1+t.2 (x-t.1) = φ x := eq
      calc
        φ x+t.2 (y-x) = φ t.1+t.2 (y-t.1) := by rw [← atX]; simp only [map_sub]; ring
        _ ≤ φ y := (hz x).2.1 y hy
    · rintro ⟨_,p,pg,pP⟩
      apply le_antisymm (upper x (inc cx))
      simpa [affineSlope] using dom x (x,p) ⟨cx,pg,pP⟩

end AFEquality.Extrusion.MixedChartWindow
