/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawGerms
import AFEquality.NormalFormQuadricGerms
import AFEquality.RulingGapExclusion

/-! Relative closedness of long gap starts in the extreme set.
The three functions are affine along each missing open interval;
their midpoint identities pass to the limiting interval. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module Filter RuledQuadric
open scoped Topology

def rawExtremeWindow (Ω : Set (Space 3)) (F : Fin 3 → Space 3 → ℝ) (b : Space 3) (c : ℝ) :=
  {z | extremeOn Ω F z} ∩ ball b c

def rawGapStarts (Ω : Set (Space 3)) (F : Fin 3 → Space 3 → ℝ) {b : Space 3} {c : ℝ}
    (j : Fin 3) (ℓ : ℝ) : Set (rawExtremeWindow Ω F b c) :=
  {x | ∃ v : Sphere 3, v.val∈gapFlatSpace Ω (F j) x.val ∧ ∀ t∈Ioo 0 ℓ, ¬extremeOn Ω F (x.val+t • v.val)}

theorem raw_unit_dist (x : Space 3) (d : Sphere 3) (t : ℝ) : dist (x+t • d.val) x=|t| := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp d.property,mul_one]

theorem GapNullBall.closed_raw_gap_starts {Ω F b R} (S : GapNullBall Ω F b R) {c ℓ : ℝ}
    (hp : 0<ℓ) (room : c+ℓ≤R) (j : Fin 3) : IsClosed (rawGapStarts Ω F (b:=b) (c:=c) j ℓ) := by
  apply closure_subset_iff_isClosed.mp
  intro x hx
  obtain ⟨z,starts,cx⟩ := mem_closure_iff_seq_limit.mp hx
  choose d flat missing using starts
  obtain ⟨v,_,m,hm,cv⟩ := (isCompact_univ : IsCompact (univ : Set (Sphere 3))).tendsto_subseq
    (fun n => mem_univ (d n))
  let y n := (z (m n)).val
  let u := d ∘ m
  have cy : Tendsto y atTop (𝓝 x.val) := (continuous_subtype_val.tendsto x).comp (cx.comp hm.tendsto_atTop)
  have xR : x.val∈ball b R := ball_subset_ball (by linarith : c≤R) x.property.2
  refine ⟨v,flat_of_converging_units S xR x.property.1 j cy cv (fun n => (z (m n)).property.1) (fun n => flat (m n)),?_⟩
  have location (w : rawExtremeWindow Ω F b c) (e : Sphere 3) (s : ℝ) (si : s∈Ioo 0 ℓ) :
      dist (w.val+s • e.val) w.val<R-dist w.val b ∧ w.val+s • e.val∈ball b R := by
    have ds := raw_unit_dist w.val e s
    rw [abs_of_pos si.1] at ds
    have term : dist w.val b<c := w.property.2
    exact ⟨by linarith [si.2],(dist_triangle _ w.val b).trans_lt (by linarith [si.2])⟩
  have affine (n : ℕ) (k : Fin 3) : ∃ A B : ℝ, ∀ s∈Ioo 0 ℓ, F k (y n+s • (u n).val)=A*s+B := by
    apply affine_on_preconnected_of_local isPreconnected_Ioo
    intro s si
    exact S.nonextreme_germs ((ball_subset_ball (by linarith : c≤R)) (z (m n)).property.2)
      (z (m n)).property.1 j (flat (m n)) s (location (z (m n)) (u n) s si).1 (missing (m n) s si) k
  intro t ti ext
  let h := min t (ℓ-t)/2
  have hpos : 0<h := half_pos (lt_min ti.1 (sub_pos.mpr ti.2))
  have hlo : 2*h≤t := by dsimp [h]; linarith [min_le_left t (ℓ-t)]
  have hhi : 2*h≤ℓ-t := by dsimp [h]; linarith [min_le_right t (ℓ-t)]
  have tp : t+h∈Ioo 0 ℓ := ⟨by linarith [ti.1],by linarith⟩
  have tm : t-h∈Ioo 0 ℓ := ⟨by linarith,by linarith [ti.2]⟩
  have cvp (s : ℝ) : Tendsto (fun n => y n+s • (u n).val) atTop (𝓝 (x.val+s • v.val)) :=
    cy.add (((continuous_subtype_val.tendsto v).comp cv).const_smul s)
  have continuous_value (k : Fin 3) (s : ℝ) (si : s∈Ioo 0 ℓ) :
      Tendsto (fun n => F k (y n+s • (u n).val)) atTop (𝓝 (F k (x.val+s • v.val))) :=
    (((S.convex k).continuousOn S.open_domain).continuousAt
      (S.open_domain.mem_nhds (S.contains (ball_subset_closedBall (location x v s si).2)))).tendsto.comp (cvp s)
  have common (k : Fin 3) : v.val∈flatDirectionsOn Ω (F k) (x.val+t • v.val) := by
    have mid : F k (x.val+(t+h) • v.val)+F k (x.val+(t-h) • v.val)=2*F k (x.val+t • v.val) := by
      apply tendsto_nhds_unique_of_eventuallyEq ((continuous_value k _ tp).add (continuous_value k _ tm))
        (tendsto_const_nhds.mul (continuous_value k _ ti))
      apply Eventually.of_forall
      intro n
      obtain ⟨A,B,line⟩ := affine n k
      change F k (y n+(t+h) • (u n).val)+F k (y n+(t-h) • (u n).val)=2*F k (y n+t • (u n).val)
      rw [line _ tp,line _ tm,line _ ti]; ring
    have plus : x.val+t • v.val+h • v.val=x.val+(t+h) • v.val := by module
    have minus : x.val+t • v.val-h • v.val=x.val+(t-h) • v.val := by module
    refine ⟨h,hpos,?_,?_,?_⟩
    · rw [plus]; exact S.contains (ball_subset_closedBall (location x v _ tp).2)
    · rw [minus]; exact S.contains (ball_subset_closedBall (location x v _ tm).2)
    · rwa [plus,minus]
  have rank := flat_lines_of_null_extreme S.open_domain isOpen_ball
    ((isCompact_closedBall b R).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
    (closure_ball_subset_closedBall.trans S.contains) F S.convex (location x v t ti).2 ext S.nullity
  have zero := rank.2 v.val common
  simpa [zero] using mem_sphere_zero_iff_norm.mp v.property

end AFEquality.Parabolic
