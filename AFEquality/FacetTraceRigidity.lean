/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChartNormalRigidity
import AFEquality.SingleFacetCut
import AFEquality.PolytopeSupport
import AFEquality.WeakContinuity
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

noncomputable section
namespace AFEquality.FacetMatrix.SimpleFacetChart
open Set MeasureTheory Filter
open scoped Pointwise RealInnerProductSpace
variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem full_first_preserves_positive {n : ℕ} (P Q : Body (n+1)) (D : Fin n → Body (n+1))
    (full : (interior (Q : Set (Space (n+1)))).Nonempty) (pos : 0 < mixedVolume (Fin.cons P D)) :
    0 < mixedVolume (Fin.cons Q D) := by
  let E : Fin (n+1) → Body (n+1) := Fin.cons P D
  let F : Fin (n+1) → Body (n+1) := Fin.cons Q D
  have sub (i : Fin (n+1)) : (affineSpan ℝ (E i : Set (Space (n+1)))).direction ≤
      (affineSpan ℝ (F i : Set (Space (n+1)))).direction := by
    cases i using Fin.cases with
    | zero =>
      change (affineSpan ℝ (P : Set (Space (n+1)))).direction ≤
        (affineSpan ℝ (Q : Set (Space (n+1)))).direction
      have topQ : affineSpan ℝ (Q : Set (Space (n+1))) = ⊤ :=
        top_unique (isOpen_interior.affineSpan_eq_top full ▸ affineSpan_mono ℝ interior_subset)
      rw [topQ,AffineSubspace.direction_top]
      exact le_top
    | succ j => exact le_rfl
  apply (mixedVolume_pos_iff_essentialCollection F).mpr
  intro I
  apply (essentialCollection_of_mixedVolume_pos E pos I).trans
  apply Submodule.finrank_mono
  exact Finset.sup_le fun i hi => (sub i).trans
    (Finset.le_sup (f:=fun i => (affineSpan ℝ (F i : Set (Space (n+1)))).direction) hi)

private theorem active_injective {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (v : J → Space n) (b : J → ℝ) (x : Space n) (hx : x ∈ (supportRegion v b).extremePoints ℝ) :
    Function.Injective (fun y : Space n => fun j : activeSet v b x => ⟪v j,y⟫) := by
  intro y z eq
  have e : x = x+(y-z) := active_normals_separate_extreme v b hx (fun j hj => by
    have ij : j ∈ activeSet v b x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
    have t : ⟪v j,y⟫ = ⟪v j,z⟫ := congrFun eq ⟨j,ij⟩
    rw [inner_add_right,inner_sub_right,t,sub_self,add_zero,hj])
  exact sub_eq_zero.mp (show y-z=0 by simpa using e.symm)

/-- A single additional facet tests the support difference at its own ray.
All other terms in its mixed area sum are at the original chart normals. -/
theorem agree_at_positive_face_weight_of_visible (A : SimpleFacetChart (m+2) ι) (C : Fin m → Body (m+2))
    (pC : ∀ j, IsPolytope (C j)) (rC : ∀ j, faceRefines A.body (C j)) (P Q : Body (m+2))
    (null : ∀ T, afVolume T P C = afVolume T Q C)
    (agree : ∀ i (T : Body (m+2)), mixedVolume (fun j => projectedFace
      ((Fin.cons T C : Fin (m+1) → Body (m+2)) j) (A.normal i)) ≠ 0 →
      h P (A.normal i).val = h Q (A.normal i).val)
    (u : Sphere (m+2)) (W : Body (m+2))
    (pos : 0 < mixedVolume (fun j => projectedFace ((Fin.cons W C : Fin (m+1) → Body (m+2)) j) u)) :
    h P u.val = h Q u.val := by
  classical
  by_cases old : ∃ i, A.normal i = u
  · obtain ⟨i,rfl⟩ := old
    exact agree i W pos.ne'
  obtain ⟨T,b,pr,pT,cT,ref,full⟩ := A.single_facet_cut u
  let N := fun j : Option ι => j.elim u A.normal
  have inj : Function.Injective N := by
    rintro (_|i) (_|j) eq
    · rfl
    · exact (old ⟨j,eq.symm⟩).elim
    · exact (old ⟨i,eq⟩).elim
    · exact congrArg some (A.injective eq)
  let E : Fin (m+1) → Body (m+2) := Fin.cons T C
  let weights := fun j => mixedVolume (fun k => projectedFace (E k) (N j))
  have form (Y : Body (m+2)) : (∑ j, h Y (N j).val * weights j) = ((m+2:ℕ):ℝ)*afVolume Y T C :=
    mixedVolume_on_support_chart T N b pr cT inj (fun x hx => active_injective _ _ x (pr ▸ hx))
      E (Fin.cases pT pC) (Fin.cases (faceRefines.refl T) (fun j => ref.trans (rC j))) Y
  have eq := (form P).trans (((congrArg (fun a : ℝ => ((m+2:ℕ):ℝ)*a)
    ((afVolume_comm P T C).trans ((null T).trans (afVolume_comm T Q C))))).trans (form Q).symm)
  rw [Fintype.sum_option,Fintype.sum_option] at eq
  have rest : (∑ i, h P (N (some i)).val*weights (some i)) = ∑ i, h Q (N (some i)).val*weights (some i) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hz : weights (some i) = 0
    · simp [hz]
    · exact congrArg (· * weights (some i)) (agree i T hz)
  rw [rest] at eq
  have proj (L : Body (m+2)) : (fun j => projectedFace ((Fin.cons L C : Fin (m+1) → Body (m+2)) j) u) =
      Fin.cons (projectedFace L u) (fun j => projectedFace (C j) u) := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  rw [proj W] at pos
  have pw : 0 < weights none := by
    change 0 < mixedVolume (fun j => projectedFace ((Fin.cons T C : Fin (m+1) → Body (m+2)) j) u)
    rw [proj T]
    exact full_first_preserves_positive _ _ _ full pos
  exact (mul_left_inj' pw.ne').mp (add_right_cancel eq)

/-- For arbitrary polytopal references on a common simple refinement and arbitrary
test bodies, a null difference that vanishes on the chart normals vanishes on the
entire support of the canonical mixed area measure with a ball. -/
theorem agree_on_ball_support_of_visible (A : SimpleFacetChart (m+2) ι)
    (C : Fin m → Body (m+2)) (pC : ∀ j, IsPolytope (C j)) (rC : ∀ j, faceRefines A.body (C j))
    (P Q : Body (m+2)) (null : ∀ T, afVolume T P C = afVolume T Q C)
    (agree : ∀ i (T : Body (m+2)), mixedVolume (fun j => projectedFace
      ((Fin.cons T C : Fin (m+1) → Body (m+2)) j) (A.normal i)) ≠ 0 →
      h P (A.normal i).val = h Q (A.normal i).val) :
    EqOn (sphereSupport P) (sphereSupport Q) (mixedAreaMeasure (Fin.cons (ballBody _) C) : Measure _).support := by
  classical
  let μ := fun T : Body (m+2) => mixedAreaMeasure (Fin.cons T C)
  let f : C(Sphere (m+2),ℝ) := (sphereSupport P-sphereSupport Q)^2
  have cf : Continuous (fun T => ∫ u, f u ∂(μ T)) := (FiniteMeasure.continuous_integral_continuousMap f).comp
    ((continuous_mixedArea_family _ mixedAreaMeasure_represents).comp (continuous_pi
      (fun j => Fin.cases continuous_id (fun _ => continuous_const) j)))
  have vanish (T : Body (m+2)) (pT : IsPolytope T) : ∫ u, f u ∂(μ T) = 0 := by
    obtain ⟨ν,hν,hs⟩ := polytopal_area_support (Fin.cons T C) (Fin.cases pT pC)
    have eq := (mixedAreaMeasure_represents (Fin.cons T C)).unique hν
    change ∫ u, f u ∂(mixedAreaMeasure (Fin.cons T C) : Measure _) = 0
    rw [eq]
    apply integral_eq_zero_of_ae
    filter_upwards [Measure.support_mem_ae (μ:=ν)] with u hu
    rw [hs] at hu
    have val := A.agree_at_positive_face_weight_of_visible C pC rC P Q null agree u T hu
    change (h P u.val - h Q u.val)^2 = 0
    rw [val,sub_self,zero_pow (by decide : 2≠0)]
  let B := ballBody (m+2)
  have on : EqOn (fun T => ∫ u, f u ∂(μ T)) (fun _ => (0:ℝ)) {T | IsPolytope T} := fun T hT => vanish T hT
  have zb : ∫ u, f u ∂(μ B) = 0 := on.closure cf continuous_const (dense_polytopes _ B)
  have nn (u) : 0 ≤ f u := sq_nonneg _
  have ae := (integral_eq_zero_iff_of_nonneg nn
    (f.continuous.integrable_of_hasCompactSupport (μ:=(μ B).toMeasure) (HasCompactSupport.of_compactSpace _))).mp zb
  intro u hu
  have eq := Measure.support_subset_of_isClosed (isClosed_eq f.continuous continuous_const) ae hu
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp eq)

theorem agree_at_positive_face_weight (A : SimpleFacetChart (m+2) ι) (C : Fin m → Body (m+2))
    (pC : ∀ j, IsPolytope (C j)) (rC : ∀ j, faceRefines A.body (C j)) (P Q : Body (m+2))
    (null : ∀ T, afVolume T P C = afVolume T Q C) (agree : ∀ i, h P (A.normal i).val = h Q (A.normal i).val)
    (u : Sphere (m+2)) (W : Body (m+2))
    (pos : 0 < mixedVolume (fun j => projectedFace ((Fin.cons W C : Fin (m+1) → Body (m+2)) j) u)) :
    h P u.val = h Q u.val :=
  A.agree_at_positive_face_weight_of_visible C pC rC P Q null (fun i _ _ => agree i) u W pos

theorem agree_on_ball_support_of_chart_normals (A : SimpleFacetChart (m+2) ι)
    (C : Fin m → Body (m+2)) (pC : ∀ j, IsPolytope (C j)) (rC : ∀ j, faceRefines A.body (C j))
    (P Q : Body (m+2)) (null : ∀ T, afVolume T P C = afVolume T Q C)
    (agree : ∀ i, h P (A.normal i).val = h Q (A.normal i).val) :
    EqOn (sphereSupport P) (sphereSupport Q) (mixedAreaMeasure (Fin.cons (ballBody _) C) : Measure _).support :=
  A.agree_on_ball_support_of_visible C pC rC P Q null (fun i _ _ => agree i)

end AFEquality.FacetMatrix.SimpleFacetChart
