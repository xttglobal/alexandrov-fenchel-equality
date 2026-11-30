/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledQuadricDenseChords
import AFEquality.GapLengthRawContinuity

/-! The dense incidence step of the exclusion of three distinct rulings, for
the functions and extreme points of a null ball. Each entry can have its own dense set. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Set Metric Module Filter Parabolic
open scoped Topology

/-- At an extreme point, a limit of unit flat directions at extreme points
is a unit flat direction of the same entry. -/
theorem flat_of_converging_units {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x ∈ ball a R) (ex : extremeOn Ω F x) (j : Fin 3)
    {z : ℕ → Space 3} {u : ℕ → Sphere 3} {v : Sphere 3}
    (cz : Tendsto z atTop (𝓝 x)) (cu : Tendsto u atTop (𝓝 v))
    (ze : ∀ n, extremeOn Ω F (z n)) (mem : ∀ n, (u n).val ∈ gapFlatSpace Ω (F j) (z n)) :
    v.val ∈ gapFlatSpace Ω (F j) x := by
  by_contra out
  let A := {w : Sphere 3 | w.val ∈ gapFlatSpace Ω (F j) x}
  have closed : IsClosed A := (gapFlatSpace Ω (F j) x).closed_of_finiteDimensional.preimage continuous_subtype_val
  obtain ⟨r,hr,sub⟩ := isOpen_iff.mp closed.isOpen_compl v out
  have base (w : Sphere 3) (hw : w.val ∈ gapFlatSpace Ω (F j) x) : w ∈ (closedBall v (r/2))ᶜ :=
    fun h => sub (closedBall_subset_ball (by linarith : r/2<r) h) hw
  have far : ∀ᶠ n in atTop, extremeOn Ω F (z n) → ∀ w : Sphere 3,
      w.val ∈ gapFlatSpace Ω (F j) (z n) → w ∈ (closedBall v (r/2))ᶜ :=
    cz (S.direction_continuity hx ex j isClosed_closedBall.isOpen_compl base)
  have near : ∀ᶠ n in atTop, u n ∈ ball v (r/2) := cu (ball_mem_nhds v (show 0<r/2 by positivity))
  obtain ⟨n,off,on⟩ := (far.and near).exists
  exact off (ze n) (u n) (mem n) (ball_subset_closedBall on)

/-- A straight quadric segment of an entry at points accumulating at x
forces its entire flat line at x to lie in the same quadric. -/
theorem quadric_flat_of_dense_germs {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x ∈ ball a R) (ex : extremeOn Ω F x) (T : Transformation) (j : Fin 3)
    (dense : x ∈ closure {z | extremeOn Ω F z ∧ ∃ u : Sphere 3, u.val ∈ gapFlatSpace Ω (F j) z ∧
      ∀ᶠ t : ℝ in 𝓝 0, splitForm (T (z+t • u.val,1))=0}) :
    ∃ u : Sphere 3, gapFlatSpace Ω (F j) x = ℝ ∙ u.val ∧ ∀ t : ℝ, splitForm (T (x+t • u.val,1))=0 := by
  obtain ⟨z,hz,cz⟩ := mem_closure_iff_seq_limit.mp dense
  choose u hu quad using fun n => (hz n).2
  obtain ⟨v,_,k,mk,cv⟩ := (isCompact_univ : IsCompact (univ : Set (Sphere 3))).tendsto_subseq
    (fun n => mem_univ (u n))
  have hit := flat_of_converging_units S hx ex j (cz.comp mk.tendsto_atTop) cv
    (fun n => (hz (k n)).1) (fun n => hu (k n))
  have vn : v.val ≠ 0 := fun h => by simpa [h] using mem_sphere_zero_iff_norm.mp v.property
  have rank := (S.flat_chord hx ex j).1
  have eq := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr hit)
    (show finrank ℝ (gapFlatSpace Ω (F j) x) ≤ finrank ℝ (ℝ ∙ v.val) by rw [rank,finrank_span_singleton vn])
  refine ⟨v,eq.symm,fun t => ?_⟩
  have cc := ((continuous_split_chart T).tendsto _).comp ((cz.comp mk.tendsto_atTop).add
    ((continuous_subtype_val.tendsto v).comp cv |>.const_smul t))
  exact tendsto_nhds_unique cc (tendsto_const_nhds.congr fun n => (split_line_of_germ T _ _ (quad (k n)) t).symm)

/-- Dense straight segments for all three entries force two of the three
intrinsic flat lines to coincide at the marked extreme point. The three
dense sets can be different. -/
theorem pair_of_dense_quadric_segments {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x ∈ ball a R) (ex : extremeOn Ω F x) (T : Transformation)
    (dense : ∀ j, x ∈ closure {z | extremeOn Ω F z ∧ ∃ u : Sphere 3, u.val ∈ gapFlatSpace Ω (F j) z ∧
      ∀ᶠ t : ℝ in 𝓝 0, splitForm (T (z+t • u.val,1))=0}) :
    ∃ i j : Fin 3, i ≠ j ∧ gapFlatSpace Ω (F i) x = gapFlatSpace Ω (F j) x := by
  choose u spaces lines using fun j => quadric_flat_of_dense_germs S hx ex T j (dense j)
  have nz (j) : (u j).val ≠ 0 := fun h => by simpa [h] using mem_sphere_zero_iff_norm.mp (u j).property
  rcases pair_of_split_germs T x (fun j => (u j).val) nz (fun j => Eventually.of_forall (lines j)) with h|h|h
  · exact ⟨0,1,by decide,(spaces 0).trans (h.trans (spaces 1).symm)⟩
  · exact ⟨0,2,by decide,(spaces 0).trans (h.trans (spaces 2).symm)⟩
  · exact ⟨1,2,by decide,(spaces 1).trans (h.trans (spaces 2).symm)⟩

end AFEquality.RuledQuadric
