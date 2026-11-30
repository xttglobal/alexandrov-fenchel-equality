/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.TriangleAtomComparison
import AFEquality.CompositeReduction
import AFEquality.SubcriticalPairing
import AFEquality.SegmentVolumes
import Mathlib.Analysis.Convex.Combination

/-! Lift the planar triangle comparison by adjoining independent orthogonal segments. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {m n d : ℕ}

private theorem included_poly (S : Submodule ℝ (Space n)) (s : Module.finrank ℝ S = d)
    {K : Body d} (p : IsPolytope K) : IsPolytope (includeBody S s K) := by
  obtain ⟨V,fin,eq⟩ := p
  let L := (includeCoordinates S s).toLinearMap
  refine ⟨L '' V,fin.image _,?_⟩
  change L '' (K : Set (Space d)) = _
  rw [eq,L.image_convexHull]

private theorem included_direction (S : Submodule ℝ (Space n)) (s : Module.finrank ℝ S = d) (K : Body d) :
    (affineSpan ℝ (includeBody S s K : Set (Space n))).direction ≤ S := by
  apply (AffineSubspace.direction_le (affineSpan_le_of_subset_coe (s₁ := S.toAffineSubspace) ?_)).trans_eq
    S.toAffineSubspace_direction
  rintro _ ⟨x,_,rfl⟩
  exact (((stdOrthonormalBasis ℝ S).reindex (finCongr s)).repr.symm x).property

private theorem h_included_normal (S : Submodule ℝ (Space n)) (s : Module.finrank ℝ S = d)
    (K : Body n) (v : Space d) : h K (includeCoordinates S s v) = h (orthogonalBody S s K) v := by
  change sSup ((innerSL ℝ (includeCoordinates S s v)) '' (K : Set _)) =
    sSup ((innerSL ℝ v) '' (orthogonalCoordinates S s '' (K : Set _)))
  rw [image_image]
  exact congrArg sSup (image_congr (fun x _ => inner_include S s v x))

private def frame (i : Fin m) : Body m := segmentBody 0 (EuclideanSpace.single i 1)

private theorem frame_poly (i : Fin m) : IsPolytope (frame i) := by
  refine ⟨{0,EuclideanSpace.single i 1},(finite_singleton _).insert _,?_⟩
  exact (convexHull_pair (𝕜:=ℝ) _ _).symm

private theorem frame_pos : 0 < mixedVolume (frame : Fin m → Body m) := by
  have eq := factorial_mixedVolume_linearImage_segments (LinearMap.id : Space m →ₗ[ℝ] Space m)
  change (m.factorial : ℝ) * mixedVolume (frame : Fin m → Body m) = _ at eq
  rw [LinearMap.det_id,abs_one] at eq
  exact pos_of_mul_pos_right (eq.symm ▸ zero_lt_one) (by positivity)

private def liftRefs (S : Submodule ℝ (Space (m+2))) (s : Module.finrank ℝ S = m)
    (c : Module.finrank ℝ Sᗮ = 2) (K : Body 2) : Fin (m+1) → Body (m+2) :=
  Fin.cons (includeBody Sᗮ c K) (includeBody S s ∘ frame)

private theorem lifted_poly (S : Submodule ℝ (Space (m+2))) (s : Module.finrank ℝ S = m)
    (c : Module.finrank ℝ Sᗮ = 2) {K : Body 2} (pK : IsPolytope K) :
    ∀ i, IsPolytope (liftRefs S s c K i) :=
  Fin.cases (included_poly _ _ pK) (fun i => included_poly _ _ (frame_poly i))

private theorem lifted_product (S : Submodule ℝ (Space (m+2))) (s : Module.finrank ℝ S = m)
    (c : Module.finrank ℝ Sᗮ = 2) (K : Body 2) (P : Body (m+2)) :
    ((m+2).choose m : ℝ) * mixedVolume (Fin.cons P (liftRefs S s c K)) =
      mixedVolume (frame : Fin m → Body m) * mixedVolume (Fin.cons (orthogonalBody Sᗮ c P) (fun _ : Fin 1 => K)) := by
  let A := includeBody S s ∘ frame
  let B : Fin 2 → Body (m+2) := Fin.cons P (fun _ : Fin 1 => includeBody Sᗮ c K)
  have p := mixedVolume_of_partition (by omega : m+2 = 2+m) S s c (Fin.cons P (liftRefs S s c K)) A B
    (fun i => included_direction S s (frame i)) (by
      simp [liftRefs,A,B,List.ofFn_succ,Function.comp_def])
  have a : orthogonalBody S s ∘ A = frame := by funext i; exact project_includeBody S s _
  have b : orthogonalBody Sᗮ c ∘ B = Fin.cons (orthogonalBody Sᗮ c P) (fun _ : Fin 1 => K) := by
    funext i
    refine Fin.cases rfl (fun _ => project_includeBody Sᗮ c K) i
  rwa [a,b] at p

/-- The two-direction defect realized in a two-plane stays realizable in the full space, with all
other slots taken up by the coordinate segments of its orthogonal complement. -/
theorem included_planar_defect (S : Submodule ℝ (Space (m+2))) (s : Module.finrank ℝ S = m)
    (c : Module.finrank ℝ Sᗮ = 2) (u v : Space 2) (ind : LinearIndependent ℝ ![u,v]) :
    ∃ (t : ℝ) (_ : 0 < t) (A B : Fin (m+1) → Body (m+2))
      (pA : ∀ i, IsPolytope (A i)) (pB : ∀ i, IsPolytope (B i)),
      (∀ i, (B i : Set (Space (m+2))) ⊆ (A i : Set (Space (m+2)))) ∧
      faceAtoms A pA - faceAtoms B pB = t • (normalAtom (includeCoordinates Sᗮ c u) +
        normalAtom (includeCoordinates Sᗮ c v) - normalAtom (includeCoordinates Sᗮ c u + includeCoordinates Sᗮ c v)) := by
  classical
  obtain ⟨T,E,pT,pE,t,inc,ht,defect⟩ := planar_defect_comparison u v ind
  let coeff : ℝ := ((m+2).choose m : ℝ)
  have cp : 0 < coeff := by dsimp [coeff]; exact_mod_cast Nat.choose_pos (by omega : m ≤ m+2)
  let density := mixedVolume (frame : Fin m → Body m)
  have dens : 0 < density := frame_pos
  let u' := includeCoordinates Sᗮ c u
  let v' := includeCoordinates Sᗮ c v
  refine ⟨((m+2:ℕ):ℝ)*density*t/(2*coeff),by positivity,liftRefs S s c T,liftRefs S s c E,
    lifted_poly S s c pT,lifted_poly S s c pE,?_,?_⟩
  · exact Fin.cases (Set.image_mono inc) (fun _ => Subset.rfl)
  apply atomTest_ext
  intro P
  let P' := orthogonalBody Sᗮ c P
  let H := h P u' + h P v' - h P (u'+v')
  let low := fun K : Body 2 => mixedVolume (Fin.cons P' (fun _ : Fin 1 => K))
  let high := fun K : Body 2 => mixedVolume (Fin.cons P (liftRefs S s c K))
  have lower : low T - low E = t * H / 2 := by
    have e := congrArg (atomTest P') defect
    simp only [map_sub,map_add,map_smul,smul_eq_mul,atomTest_normalAtom] at e
    have atest (K : Body 2) (p : IsPolytope K) :
        atomTest P' (faceAtoms (fun _ : Fin 1 => K) (fun _ => p)) = 2 * low K := faceAtoms_test _ _ _
    rw [atest,atest] at e
    change 2 * low T - 2 * low E = t * (h (orthogonalBody Sᗮ c P) u + h (orthogonalBody Sᗮ c P) v -
      h (orthogonalBody Sᗮ c P) (u+v)) at e
    simp only [← h_included_normal Sᗮ c P,map_add] at e
    change _ = t*(h P u'+h P v'-h P (u'+v'))/2
    linarith only [e]
  have product (K : Body 2) : high K = density * low K / coeff := (eq_div_iff cp.ne').mpr
    ((mul_comm _ _).trans (lifted_product S s c K P))
  simp only [map_sub,map_add,map_smul,smul_eq_mul,atomTest_normalAtom]
  simp only [atomTest]
  rw [faceAtoms_test,faceAtoms_test]
  change ((m+2:ℕ):ℝ)*high T - ((m+2:ℕ):ℝ)*high E = ((m+2:ℕ):ℝ)*density*t/(2*coeff)*H
  rw [← mul_sub,product,product,← sub_div,← mul_sub,lower]
  ring

/-- Every pair of independent Euclidean directions is contained in its own two-plane. -/
theorem defect_comparisons (m : ℕ) : HasDefectComparisons m := by
  classical
  intro x y hxy
  let R := Submodule.span ℝ (range ![x,y])
  let S := Rᗮ
  have dr : Module.finrank ℝ R = 2 := (finrank_span_eq_card hxy).trans (Fintype.card_fin _)
  have s : Module.finrank ℝ S = m := by
    have h := R.finrank_add_finrank_orthogonal
    simp only [dr,finrank_euclideanSpace,Fintype.card_fin] at h
    dsimp only [S]; omega
  have c : Module.finrank ℝ Sᗮ = 2 := by change Module.finrank ℝ Rᗮᗮ = 2; rw [R.orthogonal_orthogonal,dr]
  let π := orthogonalCoordinates Sᗮ c
  let ι := includeCoordinates Sᗮ c
  have recover (v : Space (m+2)) (hv : v ∈ R) : ι (π v) = v := by
    have inside : v ∈ Sᗮ := R.le_orthogonal_orthogonal hv
    have eq := Sᗮ.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v,inside⟩
    simpa [ι,π,includeCoordinates,orthogonalCoordinates] using congrArg Subtype.val eq
  have hx : ι (π x) = x := recover _ (Submodule.subset_span (show x ∈ range ![x,y] from ⟨0,rfl⟩))
  have hy : ι (π y) = y := recover _ (Submodule.subset_span (show y ∈ range ![x,y] from ⟨1,rfl⟩))
  have line : LinearIndependent ℝ ![π x,π y] := by
    apply LinearIndependent.of_comp ι.toLinearMap
    have e : ι.toLinearMap ∘ ![π x,π y] = ![x,y] := by
      funext i
      fin_cases i
      · exact hx
      · exact hy
    simpa only [e] using hxy
  have res := included_planar_defect S s c (π x) (π y) line
  simpa only [show includeCoordinates Sᗮ c (π x) = x from hx,show includeCoordinates Sᗮ c (π y) = y from hy] using res

/-- The composite body exists and is unique modulo translation in every subspace of intrinsic
dimension at least two. Both the ambient bodies and all intrinsic test bodies are arbitrary. -/
theorem composite_body_exists_unique_translate {q m : ℕ}
    (S : Submodule ℝ (Space (q+(m+1)+1))) (s : Module.finrank ℝ S = m+2)
    (c : Module.finrank ℝ Sᗮ = q) (B : Fin q → Body (q+(m+1)+1)) (X : Body (q+(m+1)+1)) :
    ∃ Q : Body (m+2), (∀ A : Fin (m+1) → Body (m+2),
      ((q+(m+1)+1).factorial : ℝ) * mixedVolume (Fin.cons X (Fin.append B (includeBody S s ∘ A))) =
      ((m+2).factorial : ℝ) * mixedVolume (Fin.cons Q A)) ∧
      ∀ Q' : Body (m+2), (∀ A : Fin (m+1) → Body (m+2),
      ((q+(m+1)+1).factorial : ℝ) * mixedVolume (Fin.cons X (Fin.append B (includeBody S s ∘ A))) =
      ((m+2).factorial : ℝ) * mixedVolume (Fin.cons Q' A)) → ∃ z : Space (m+2), Q' = Q + pointBody z := by
  obtain ⟨Q,hQ⟩ := composite_body_of_defect_comparisons (defect_comparisons m) S s c B X
  refine ⟨Q,hQ,fun Q' h' => translate_of_all_pairings (defect_comparisons m) Q' Q (fun A => ?_)⟩
  exact mul_left_cancel₀ (by positivity : ((m+2).factorial : ℝ) ≠ 0) ((h' A).symm.trans (hQ A))

end AFEquality.SubspaceProduct
