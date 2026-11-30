/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.PrescribedFacetNormals
import AFEquality.CriticalCollections
import Mathlib.MeasureTheory.Constructions.HaarToSphere

noncomputable section
namespace AFEquality
open Set Filter MeasureTheory
open scoped Pointwise RealInnerProductSpace Classical
variable {n k m : ℕ}

/-- Each nonempty subfamily spans at least two more dimensions than the
number of bodies it contains. -/
def SupercriticalCollection (C : Fin k → Body n) : Prop :=
  ∀ I : Finset (Fin k), I.Nonempty → I.card+2 ≤ collectionRank C I

theorem SupercriticalCollection.critical {C : Fin k → Body n} (sc : SupercriticalCollection C) :
    CriticalCollection C := fun I hi => by have := sc I hi; omega

theorem collectionSpan_linearImage (L : Space n →ₗ[ℝ] Space m) (C : Fin k → Body n) (I : Finset (Fin k)) :
    (collectionSpan C I).map L = collectionSpan (fun i => linearImage L (C i)) I := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [collectionSpan]
  | insert i I hi ih =>
    simp only [collectionSpan,Finset.sup_insert] at ih ⊢
    rw [Submodule.map_sup,ih]
    congr 1
    simp only [direction_affineSpan]
    exact L.toAffineMap.map_vectorSpan

theorem collectionSpan_cons_tail (H : Body n) (D : Fin k → Body n) (I : Finset (Fin k)) :
    collectionSpan (Fin.cons H D) (I.map (Fin.succEmb k)) = collectionSpan D I := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [collectionSpan]
  | insert i I hi ih =>
    simp only [collectionSpan,Finset.map_insert,Finset.sup_insert] at ih ⊢
    rw [ih]
    rfl

theorem tangentCoordinates_ker (u : Sphere (n+1)) : (tangentCoordinates u).ker = ℝ ∙ u.val := by
  apply le_antisymm
  · intro x hx
    refine Submodule.mem_span_singleton.mpr ⟨(rotateNormal u x) 0,?_⟩
    apply (rotateNormal u).injective
    rw [map_smul,rotateNormal_self]
    ext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · have e := congrArg (fun z : Space n => z k) (LinearMap.mem_ker.mp hx)
      change (rotateNormal u x) ((0 : Fin (n+1)).succAbove k) = 0 at e
      simpa [Fin.zero_succAbove] using e.symm
  · apply (Submodule.span_singleton_le_iff_mem ..).mpr
    apply LinearMap.mem_ker.mpr
    ext j
    change (rotateNormal u u.val) ((0 : Fin (n+1)).succAbove j) = 0
    simp [rotateNormal_self,Fin.zero_succAbove]

/-- Projecting away one line loses at most one dimension. A subspace that
does not contain the projecting direction keeps its dimension exactly. -/
theorem projected_rank_loss (u : Sphere (n+1)) (S : Submodule ℝ (Space (n+1))) :
    Module.finrank ℝ (S.map (tangentCoordinates u)) + (if u.val ∈ S then 1 else 0) = Module.finrank ℝ S := by
  classical
  let L := tangentCoordinates u
  have rank := (L.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict] at rank
  have dim := (S.equivSubtypeMap (L.ker.comap S.subtype)).finrank_eq
  rw [Submodule.map_comap_subtype] at dim
  rw [dim] at rank
  change Module.finrank ℝ (S.map L) + (if u.val ∈ S then 1 else 0) = _
  have ker : L.ker = ℝ ∙ u.val := tangentCoordinates_ker u
  rw [ker] at rank
  by_cases mem : u.val ∈ S
  · rw [if_pos mem]
    have ne : u.val ≠ 0 := fun e => by simpa [e] using mem_sphere_zero_iff_norm.mp u.property
    have span : S ⊓ ℝ ∙ u.val = ℝ ∙ u.val := inf_eq_right.mpr ((Submodule.span_singleton_le_iff_mem ..).mpr mem)
    have measured : Module.finrank ℝ (S ⊓ ℝ ∙ u.val : Submodule ℝ (Space (n+1))) = 1 :=
      (congrArg (fun Z : Submodule ℝ (Space (n+1)) => Module.finrank ℝ Z) span).trans (finrank_span_singleton ne)
    exact (congrArg (Module.finrank ℝ (S.map L) + ·) measured.symm).trans rank
  · rw [if_neg mem]
    have span : S ⊓ ℝ ∙ u.val = ⊥ := (Submodule.disjoint_span_singleton_of_notMem mem).eq_bot
    have measured : Module.finrank ℝ (S ⊓ ℝ ∙ u.val : Submodule ℝ (Space (n+1))) = 0 :=
      (congrArg (fun Z : Submodule ℝ (Space (n+1)) => Module.finrank ℝ Z) span).trans (by simp)
    exact (congrArg (Module.finrank ℝ (S.map L) + ·) measured.symm).trans rank

theorem SupercriticalCollection.project_tail {H : Body (m+3)} {D : Fin m → Body (m+3)}
    (sc : SupercriticalCollection (Fin.cons H D)) (u : Sphere (m+3))
    (generic : ∀ I : Finset (Fin m), I.Nonempty → collectionRank D I = I.card+2 → u.val ∉ collectionSpan D I) :
    SupercriticalCollection (fun i => linearImage (tangentCoordinates u) (D i)) := by
  intro I hi
  have old := sc (I.map (Fin.succEmb m)) hi.map
  rw [Finset.card_map,collectionRank,collectionSpan_cons_tail] at old
  change I.card+2 ≤ Module.finrank ℝ (collectionSpan (fun i => linearImage (tangentCoordinates u) (D i)) I)
  rw [← collectionSpan_linearImage]
  let S : Submodule ℝ (Space (m+3)) := collectionSpan D I
  let a := Module.finrank ℝ S
  let b := Module.finrank ℝ (S.map (tangentCoordinates u))
  have prior : I.card+2 ≤ a := old
  have loss : b + (if u.val ∈ S then 1 else 0) = a := projected_rank_loss u S
  change I.card+2 ≤ b
  by_cases e : collectionRank D I = I.card+2
  · have avoid : u.val ∉ S := generic I hi e
    rw [if_neg avoid,add_zero] at loss
    exact loss ▸ prior
  · have unequal : a ≠ I.card+2 := e
    split_ifs at loss <;> omega

theorem SupercriticalCollection.tight_excludes_reference_span {H : Body (m+3)} {D : Fin m → Body (m+3)}
    (sc : SupercriticalCollection (Fin.cons H D)) (I : Finset (Fin m))
    (tight : collectionRank D I = I.card+2) :
    ¬ (affineSpan ℝ (H : Set (Space (m+3)))).direction ≤ collectionSpan D I := by
  classical
  intro incl
  let J := I.map (Fin.succEmb m)
  have notin : (0 : Fin (m+1)) ∉ J := by simp [J]
  have b := sc (insert 0 J) (Finset.insert_nonempty _ _)
  have span : collectionSpan (Fin.cons H D) (insert 0 J) = collectionSpan D I := by
    rw [collectionSpan,Finset.sup_insert,← collectionSpan,collectionSpan_cons_tail]
    exact sup_eq_right.mpr incl
  rw [collectionRank,span,Finset.card_insert_of_notMem notin] at b
  have count : J.card = I.card := Finset.card_map _
  change Module.finrank ℝ (collectionSpan D I) = I.card+2 at tight
  omega

theorem sphere_avoids_submodule {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    [μ.IsAddHaarMeasure] (S : Submodule ℝ V) (proper : S ≠ ⊤) :
    ∀ᵐ u : Metric.sphere (0 : V) 1 ∂μ.toSphere, u.val ∉ S := by
  apply ae_iff.mpr
  have measurable : MeasurableSet {u : Metric.sphere (0 : V) 1 | u.val ∈ S} :=
    S.closed_of_finiteDimensional.measurableSet.preimage continuous_subtype_val.measurable
  rw [show {u : Metric.sphere (0:V) 1 | ¬u.val ∉ S} = {u | u.val ∈ S} by ext; simp,
    μ.toSphere_apply' measurable]
  have inc : Ioo (0:ℝ) 1 • (Subtype.val '' {u : Metric.sphere (0:V) 1 | u.val ∈ S}) ⊆ (S : Set V) := by
    rintro x ⟨a,_,_,⟨u,hu,rfl⟩,rfl⟩
    exact S.smul_mem _ hu
  rw [measure_mono_null inc (Measure.addHaar_submodule μ S proper),mul_zero]

/-- Almost every line in the reference body's direction space preserves
supercriticality after deleting that reference and projecting the rest. -/
theorem SupercriticalCollection.ae_project_tail {H : Body (m+3)} {D : Fin m → Body (m+3)}
    (sc : SupercriticalCollection (Fin.cons H D)) :
    let S := (affineSpan ℝ (H : Set (Space (m+3)))).direction
    ∀ᵐ v : Metric.sphere (0 : S) 1 ∂(volume : Measure S).toSphere,
      let u : Sphere (m+3) := ⟨(v.val : Space (m+3)),mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp v.property)⟩
      SupercriticalCollection (fun i => linearImage (tangentCoordinates u) (D i)) := by
  classical
  let S := (affineSpan ℝ (H : Set (Space (m+3)))).direction
  have good (I : Finset (Fin m)) : ∀ᵐ v : Metric.sphere (0 : S) 1 ∂(volume : Measure S).toSphere,
      collectionRank D I = I.card+2 → (v.val : Space (m+3)) ∉ collectionSpan D I := by
    by_cases tight : collectionRank D I = I.card+2
    · let J := (collectionSpan D I).comap S.subtype
      have proper : J ≠ ⊤ := by
        intro e
        apply sc.tight_excludes_reference_span I tight
        intro x hx
        change (⟨x,hx⟩ : S) ∈ J
        rw [e]
        trivial
      filter_upwards [sphere_avoids_submodule (volume : Measure S) J proper] with v hv _
      exact hv
    · exact Eventually.of_forall (fun _ e => (tight e).elim)
  filter_upwards [ae_all_iff.mpr good] with v hv
  exact sc.project_tail _ (fun I _ e => hv I e)

end AFEquality
