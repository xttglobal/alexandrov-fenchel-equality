/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.BladeGluing
import AFEquality.SignedCriticalBlocks
import AFEquality.BlockPresentations
import AFEquality.ThreeDimensionalBlock

/-! One fixed radial interpolant for every polytopal replacement in a
maximal critical block with the same complementary references. -/

noncomputable section
namespace AFEquality.SubspaceProduct
open Set MeasureTheory FacetMatrix.SimpleFacetChart
open scoped RealInnerProductSpace
variable {m q d k : ℕ}

private theorem glue_reordered_presentations (dim : m=q+d) (positive : 0<d)
    (S : Submodule ℝ (Space (m+1))) (s : Module.finrank ℝ S=d+1) (c : Module.finrank ℝ Sᗮ=q)
    (R : Fin q → Body (m+1)) (pos : 0 < mixedVolume (orthogonalBody Sᗮ c ∘ R)) (g : C(Sphere (m+1),ℝ)) :
    ∃ f : C(Sphere (d+1),ℝ), ∀ (F : Fin m → Body (m+1)) (A : Fin d → Body (d+1)) (v : Fin d → Space (m+1)),
      (List.ofFn F).Perm (List.ofFn R ++ List.ofFn (fun j => includeBody S s (A j)+pointBody (v j))) →
      (∀ j, IsPolytope (A j)) →
      (∀ M N : Body (d+1), (∀ z ∈ (mixedAreaMeasure F).toMeasure.support,
        g z=h (includeBody S s M) z.val-h (includeBody S s N) z.val) →
        ∀ z ∈ (mixedAreaMeasure F).toMeasure.support, g z=radialValue f (orthogonalCoordinates S s z.val)) ∧
      ∃ M N : Body (d+1), ∀ z ∈ (mixedAreaMeasure F).toMeasure.support, radialValue f (orthogonalCoordinates S s z.val)=
        h (includeBody S s M) z.val-h (includeBody S s N) z.val := by
  subst m
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨f,all⟩ := universal_finite_block_gluing S s c R pos g
    refine ⟨f,fun F A v perm poly => ?_⟩
    rw [area_of_block_presentation S s F R A v perm]
    have finite := finite_polytopal_area_support A poly
    obtain ⟨M,N,_,_,eq⟩ := interpolate_radial_on_block S s c R A finite f
    refine ⟨fun M N localEq => all A finite M N ?_,M,N,eq⟩
    exact fun z hz => (localEq z hz).trans (by rw [h_includeBody,h_includeBody])

theorem glue_selected_block (C : Fin k → Body (k+2)) (hc : CriticalCollection C) (I : BlockIndex C)
    (f : C(Sphere (k+2),ℝ)) :
    ∃ ψ : C(Sphere (I.val.card+1),ℝ), ∀ G : Fin k → Body (k+2), (∀ j ∉ I.val, G j=C j) →
      (∀ j ∈ I.val, (affineSpan ℝ (G j : Set (Space (k+2)))).direction ≤ collectionSpan C I.val) →
      (∀ j ∈ I.val, IsPolytope (G j)) →
      (∀ M N : Body (I.val.card+1), (∀ z ∈ (mixedAreaMeasure (Fin.cons (ballBody _) G)).toMeasure.support,
        f z=h (I.embed M) z.val-h (I.embed N) z.val) → ∀ z ∈ (mixedAreaMeasure (Fin.cons (ballBody _) G)).toMeasure.support,
          f z=radialValue ψ (orthogonalCoordinates (collectionSpan C I.val) I.property.2.1 z.val)) ∧
      ∃ M N : Body (I.val.card+1), ∀ z ∈ (mixedAreaMeasure (Fin.cons (ballBody _) G)).toMeasure.support,
        radialValue ψ (orthogonalCoordinates (collectionSpan C I.val) I.property.2.1 z.val)=h (I.embed M) z.val-h (I.embed N) z.val := by
  let S := collectionSpan C I.val
  let d := I.property.2.1
  let c := critical_complement_dimension C I.val d
  let B := ballBody (k+2)
  let R : Fin (I.valᶜ.card+1) → Body (k+2) := Fin.cons B (C ∘ I.valᶜ.orderEmbOfFin rfl)
  have card : I.valᶜ.card+I.val.card=k := by simp
  let π := orthogonalBody Sᗮ c
  have pR : π ∘ R = Fin.cons (π B) (π ∘ C ∘ I.valᶜ.orderEmbOfFin rfl) := funext fun j => Fin.cases rfl (fun _ => rfl) j
  have pos : 0 < mixedVolume (π ∘ R) := by rw [pR]; exact (critical_block_nondegeneracy C I.val hc d).1
  obtain ⟨ψ,all⟩ := glue_reordered_presentations (q:=I.valᶜ.card+1) (d:=I.val.card) (by omega : k+1=I.valᶜ.card+1+I.val.card)
    (Finset.card_pos.mpr I.property.1) S d c R pos f
  refine ⟨ψ,fun G rest inside poly => ?_⟩
  let A := orthogonalBody S d ∘ G ∘ I.val.orderEmbOfFin rfl
  choose v hv using fun j => translated_include_projection S d (G (I.val.orderEmbOfFin rfl j))
    (inside _ (I.val.orderEmbOfFin_mem _ j))
  have selected : G ∘ I.val.orderEmbOfFin rfl=fun j => includeBody S d (A j)+pointBody (v j) := funext hv
  have fixed : G ∘ I.valᶜ.orderEmbOfFin rfl=C ∘ I.valᶜ.orderEmbOfFin rfl :=
    funext fun j => rest _ (Finset.mem_compl.mp (I.valᶜ.orderEmbOfFin_mem _ j))
  have perm := (partition_list G I.val).cons B
  rw [selected,fixed] at perm
  exact all (Fin.cons B G) A v (by simpa only [R,List.ofFn_cons,List.cons_append] using perm)
    (fun j => isPolytope_linearImage _ (poly _ (I.val.orderEmbOfFin_mem _ j)))

end AFEquality.SubspaceProduct
