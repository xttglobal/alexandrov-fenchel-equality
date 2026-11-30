/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FacetMatrixRows
import AFEquality.FacetInterior
import AFEquality.FacetVariation
import AFEquality.StrictMixedMonotonicity

noncomputable section
namespace AFEquality.FacetMatrix
open Set
open scoped Pointwise RealInnerProductSpace NNReal
variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A common simple summand of a pencil supplies a positive multiple of
every body in its coarser support cone as a Minkowski summand. -/
theorem summand_of_positive_pencil {n : ℕ} (K E B : Body n) (u : ι → Space n) (b : ι → ℝ)
    (hb : ∀ i, 0 < b i) (he : (K : Set _) = supportRegion u b) (hk : IsPolytope K)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Bijective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫))
    (href : faceRefines K B) (pencil : ∃ (t : ℝ) (J : Body n), 0 < t ∧ E = J + t • K) :
    ∃ (c : ℝ≥0) (T : Body n), 0 < c ∧ E = c • B + T := by
  obtain ⟨a,L,ha,_,_,eq⟩ := exists_minkowski_complement_on_simple_fan K B u b hb he hk simple href
  obtain ⟨t,J,ht,rfl⟩ := pencil
  let c := t/a
  have hc : 0 < c := div_pos ht ha
  refine ⟨⟨c,hc.le⟩,J+c • L,by exact_mod_cast hc,?_⟩
  change J+t • K = c • B + (J+c • L)
  have hc' : c * a = t := div_mul_cancel₀ _ ha.ne'
  rw [← hc',← smul_smul,← eq,smul_add]
  abel

private theorem project_positive_summand {n : ℕ} (E B : Body (n+1)) (u : Sphere (n+1))
    (summand : ∃ (c : ℝ≥0) (T : Body (n+1)), 0 < c ∧ E = c • B + T) :
    ∃ (c : ℝ≥0) (T : Body n), 0 < c ∧ projectedFace E u = c • projectedFace B u + T := by
  obtain ⟨c,T,hc,rfl⟩ := summand
  refine ⟨c,projectedFace T u,hc,?_⟩
  change projectedFace ((c:ℝ) • B + T) u = (c:ℝ) • projectedFace B u + _
  rw [projectedFace_add,projectedFace_smul B u (show 0 < (c:ℝ) from hc)]

/-- In the matrix of mixed facet volumes the off-diagonal entry is
nonnegative, and is strictly positive whenever the two fine facets meet. -/
theorem supportMatrix_positive_on_contacts (K H : Body (m+3)) (D : Fin m → Body (m+3))
    (u : ι → Sphere (m+3)) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion (fun i => (u i).val) b)
    (simple : ∀ x ∈ (K : Set (Space (m+3))).extremePoints ℝ,
      Function.Bijective (fun y : Space (m+3) => fun i : activeSet (fun i => (u i).val) b x => ⟪(u i).val,y⟫))
    (tight : ∀ i, h K (u i).val = b i)
    (X : ι → Body (m+3)) (a : ι → ℝ) (ha : ∀ j, 0 < a j) (refX : ∀ i, faceRefines K (X i))
    (coord : ∀ j i, h (X j) (u i).val = (if i=j then 1 else 0) + a j * h K (u i).val)
    (summand : ∀ i B, faceRefines K B → ∃ (c : ℝ≥0) (T : Body (m+3)), 0 < c ∧ (Fin.cons H D : Fin (m+1) → Body (m+3)) i = c • B + T)
    (i j : ι) (ne : i ≠ j) : 0 ≤ supportMatrix K H D u X a i j ∧
    ((exposedFace K (u i).val ∩ exposedFace K (u j).val).Nonempty → 0 < supportMatrix K H D u X a i j) := by
  let z := u i
  let Q := projectedFace (a j • K) z
  let P := projectedFace (X j) z
  let E : Fin (m+1) → Body (m+2) := Fin.cons (projectedFace H z) (fun k => projectedFace (D k) z)
  have facet_eq : Q = a j • projectedFace K z := projectedFace_smul K z (ha j)
  obtain ⟨inc,gap⟩ := basis_facet_variation K (X j) u b he (fun x hx => (simple x hx).1)
    (refX j) (ha j) j (coord j) i ne
  rw [← facet_eq] at inc gap
  have key : supportMatrix K H D u X a i j =
      (mixedVolume (Fin.cons P E) - mixedVolume (Fin.cons Q E)) / (m+3 : ℝ) := by
    change facetRow H D z (X j) - a j * facetRow H D z K = _
    rw [← facetRow_smul H D z _ (ha j).le,facetRow,facetRow,← sub_div]
    rfl
  rw [key]
  have den : 0 < (m+3:ℝ) := by positivity
  constructor
  · exact div_nonneg (sub_nonneg.mpr (mixedVolume_mono_of_area (mixedAreaMeasure_represents E) inc)) den.le
  · intro meet
    have notsubset : ¬ (P : Set (Space (m+2))) ⊆ (Q : Set _) := by
      intro sub
      have bound := (support_le P (innerSL ℝ (tangentCoordinates z (u j).val))).mpr fun _ hx => le_support Q _ (sub hx)
      change h P _ ≤ h Q _ at bound
      linarith only [bound,gap meet]
    have interiorQ : (interior (Q : Set (Space (m+2)))).Nonempty := by
      rw [facet_eq,ConvexBody.coe_smul,interior_smul₀ (ha j).ne']
      exact (projectedFace_interior_of_simple K u b he (fun x hx => (simple x hx).2) i (tight i)).smul_set
    have inc' : (Q : Set (Space (m+2))) ⊆ (P : Set _) := inc
    have vol := bodyVolume_lt_of_proper_inclusion inc' (interiorQ.mono (interior_mono inc')) notsubset
    apply div_pos (sub_pos.mpr _) den
    apply mixedVolume_lt_of_summands (fun F => (mixedAreaMeasure F).toMeasure) mixedAreaMeasure_represents inc' vol E
    intro k Y choice
    have ident : E k = projectedFace ((Fin.cons H D : Fin (m+1) → Body (m+3)) k) z := by
      refine Fin.cases ?_ (fun l => ?_) k <;> rfl
    rw [ident]
    rcases choice with rfl|rfl
    · exact project_positive_summand _ (X j) z (summand k (X j) (refX j))
    · exact project_positive_summand _ (a j • K) z (summand k _ ((faceRefines.refl K).smul (ha j).le))

/-- The distinguished row mass is positive in a common simple pencil. -/
theorem facetRow_self_positive (K H : Body (m+3)) (D : Fin m → Body (m+3)) (u : Sphere (m+3))
    (full : (interior (projectedFace H u : Set (Space (m+2)))).Nonempty)
    (refH : faceRefines K H)
    (summand : ∀ i B, faceRefines K B → ∃ (c : ℝ≥0) (T : Body (m+3)), 0 < c ∧ (Fin.cons H D : Fin (m+1) → Body (m+3)) i = c • B + T) :
    0 < afVolume (projectedFace H u) (projectedFace H u) (fun j => projectedFace (D j) u) := by
  let P := projectedFace H u
  let E : Fin (m+1) → Body (m+2) := Fin.cons P (fun j => projectedFace (D j) u)
  obtain ⟨x,hx⟩ := exposedFace_nonempty H u.val
  let Q := pointBody (tangentCoordinates u x)
  have inc : (Q : Set (Space (m+2))) ⊆ (P : Set _) := by
    apply Set.singleton_subset_iff.mpr
    change tangentCoordinates u x ∈ (projectedFace H u : Set _)
    rw [coe_projectedFace_eq_image_tangentCoordinates]
    exact ⟨x,hx,rfl⟩
  have vP : 0 < bodyVolume P := ENNReal.toReal_pos
    (MeasureTheory.Measure.measure_pos_of_nonempty_interior MeasureTheory.volume full).ne' P.isCompact.measure_ne_top
  have vQ : bodyVolume Q = 0 := by
    change MeasureTheory.volume.real ({tangentCoordinates u x} : Set (Space (m+2))) = 0
    simp [MeasureTheory.measureReal_def]
  have bound := mixedVolume_lt_of_summands (fun F => (mixedAreaMeasure F).toMeasure) mixedAreaMeasure_represents inc
    (lt_of_eq_of_lt vQ vP) E (by
      intro k Y choice
      have eq : E k = projectedFace ((Fin.cons H D : Fin (m+1) → Body (m+3)) k) u := by
        refine Fin.cases ?_ (fun _ => ?_) k <;> rfl
      rw [eq]
      rcases choice with rfl|rfl
      · exact project_positive_summand _ H u (summand k H refH)
      · simpa only [projectedFace_pointBody] using
          project_positive_summand _ (pointBody x) u (summand k _ (faceRefines_pointBody K x)))
  rw [mixedVolume_point (Ks := Fin.cons Q E) 0 (tangentCoordinates u x) (Fin.cons_zero ..)] at bound
  exact bound

end AFEquality.FacetMatrix
