/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NormalFormFlatPair
import AFEquality.RuledQuadricNullChart
import AFEquality.RuledQuadricNormalForm

/-! At every extreme point of a null gnomonic chart the intrinsic flat of
each entry is detected by a midpoint test of any length inside the null ball. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Set Metric Extrusion MeasureTheory Parabolic Module

private def translate (x : Space 3) := affineHomogeneous (AffineEquiv.constVAdd ℝ (Space 3) x)

private theorem translated (x y : Space 3) : chart (translate x) y=x+y ∧ weight (translate x) y=1 := by
  simp [translate,chart,weight]

private theorem chord_at_origin (i : Fin 4) (C : Fin 3 → Body 4) {r : ℝ} (hr : 0<r)
    (ext : gnomonic i 0 ∈ extremeDirections C)
    (zero : (mixedAreaMeasure C).toMeasure (gnomonic i '' ball 0 r)=0) (j : Fin 3) :
    let f := chartFunction i (C j)
    let S := Submodule.span ℝ (symmetricFlatDirections f 0)
    finrank ℝ S=1 ∧ ∀ u : Sphere 3, u.val ∈ S ↔ midpointFlat f 0 u (r/2) := by
  classical
  let e := Equiv.swap (0 : Fin 3) j
  let tail (k : Fin 2) := C (e k.succ)
  have reorder : C ∘ e = Fin.cons (C j) tail := by
    funext k
    exact Fin.cases (by simp [e]) (fun _ => rfl) k
  have ext' := extreme_is_subtuple C e.toEmbedding ext
  change gnomonic i 0 ∈ extremeDirections (C ∘ e) at ext'
  rw [reorder] at ext'
  have eq := SubspaceProduct.mixedArea_list_perm (C ∘ e) C (e.ofFn_comp_perm C)
  rw [reorder] at eq
  obtain ⟨T,rank,along⟩ := null_extreme_flat_chord i (C j) tail hr ext' (eq.symm ▸ zero)
  let f := chartFunction i (C j)
  have flat := (along 0 T.zero_mem (mem_ball_self hr)).2.2
  change symmetricFlatDirections f 0 = T at flat
  have span : Submodule.span ℝ (symmetricFlatDirections f 0) = T := by rw [flat,Submodule.span_eq]
  change finrank ℝ (Submodule.span ℝ (symmetricFlatDirections f 0)) = _ ∧ _
  refine ⟨span ▸ rank,?_⟩
  intro u
  constructor
  · intro h
    have hu : u.val ∈ T := span ▸ h
    obtain ⟨p,hp⟩ := subgradOn_nonempty isOpen_univ (convexOn_chartFunction i (C j)) (mem_univ (0:Space 3))
    have get (s : ℝ) (hs : |s| < r) : s • u.val ∈ contactSet univ f p := by
      have b : s • u.val ∈ ball 0 r := by
        rwa [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,mem_sphere_zero_iff_norm.mp u.property,mul_one]
      exact ⟨trivial,(along _ (T.smul_mem s hu) b).2.1 hp⟩
    have lt : |r/2| < r := by rw [abs_of_pos (by positivity)]; linarith
    have plus := contact_intercept (get (r/2) lt) (show 0 ∈ contactSet univ f p from ⟨trivial,hp⟩)
    have minus := contact_intercept (get (-(r/2)) (by rwa [abs_neg]))
      (show 0 ∈ contactSet univ f p from ⟨trivial,hp⟩)
    change f (0 + (r/2) • u.val)+f (0-(r/2) • u.val)=2*f 0
    simp only [zero_add,zero_sub]
    simp only [neg_smul,map_neg,map_zero] at plus minus
    linarith
  · intro h
    exact Submodule.subset_span ⟨r/2,by positivity,h⟩

/-- The common test radius depends only on a ball around the point that fits
in the original null set, independently of the direction and of the entry. -/
theorem uniform_chords_on_null_chart (i : Fin 4) (C : Fin 3 → Body 4) {D : Set (Space 3)}
    (hd : IsOpen D) (zero : mixedMongeAmpereMass univ D (fun j => chartFunction i (C j))=0)
    (x : Space 3) (ext : x ∈ functionExtremePoints (fun j => chartFunction i (C j)))
    {r : ℝ} (hr : 0<r) (inside : ∀ y ∈ ball 0 r, x+y ∈ D) (j : Fin 3) :
    let f := chartFunction i (C j)
    let S := Submodule.span ℝ (symmetricFlatDirections f x)
    finrank ℝ S=1 ∧ ∀ u : Sphere 3, u.val ∈ S ↔ midpointFlat f x u (r/2) := by
  let M := translate x
  let B (k : Fin 3) := dualBody (normalMap i M) (C k)
  let F (k : Fin 3) := chartFunction i (C k)
  let G (k : Fin 3) := chartFunction i (B k)
  have pos (y : Space 3) : y ∈ domain M := by
    change 0 < weight (translate x) y
    rw [(translated x y).2]
    norm_num
  have heights (k : Fin 3) (y : Space 3) : G k y=F k (x+y) := by
    change chartFunction i (dualBody (normalMap i M) (C k)) y=_
    rw [chartFunction_dualBody i M _ (pos y),perspective]
    simp [M,(translated x y).1,(translated x y).2,F]
  have flats (f g : Space 3 → ℝ) (rep : ∀ y, g y = f (x+y)) :
      symmetricFlatDirections g 0 = symmetricFlatDirections f x := by
    ext d
    simp [symmetricFlatDirections,rep,sub_eq_add_neg]
  have exB : 0 ∈ functionExtremePoints G := by
    intro I hI
    have rep (y) : (∑ k ∈ I,G k) y=(∑ k ∈ I,F k) (x+y) := by simp [Finset.sum_apply,heights]
    rw [flats _ _ rep]
    exact ext I hI
  have nullB := chart_bodies_null i M C isOpen_ball hd (fun y _ => pos y)
    (fun y hy => (translated x y).1.symm ▸ inside y hy) zero
  have result := chord_at_origin i B hr ((gnomonic_extreme_iff i B 0).mpr exB)
    ((mixed_chart_null_iff i B isOpen_ball).mp nullB) j
  change finrank ℝ (Submodule.span ℝ (symmetricFlatDirections (G j) 0))=1 ∧ _ at result
  have eq := flats (F j) (G j) (heights j)
  change finrank ℝ (Submodule.span ℝ (symmetricFlatDirections (F j) x))=1 ∧ _
  refine ⟨eq ▸ result.1,fun u => ?_⟩
  have test := result.2 u
  change u.val ∈ Submodule.span ℝ (symmetricFlatDirections (G j) 0) ↔ midpointFlat (G j) 0 u _ at test
  simpa [eq,midpointFlat,heights,sub_eq_add_neg,F] using test

/-- On a null ball the exceptional index is stable near the center as soon as
three distinct flats have been ruled out at its extreme points. -/
theorem fixed_pair_on_null_chart (σ : Equiv.Perm (Fin 3)) (i : Fin 4) (C : Fin 3 → Body 4)
    (a : Space 3) {R : ℝ} (hR : 0<R)
    (zero : mixedMongeAmpereMass univ (ball a R) (fun j => chartFunction i (C j))=0)
    (atA : a ∈ functionExtremePoints (fun j => chartFunction i (C j))) :
    let F (j : Fin 3) := chartFunction i (C j)
    let T (j : Fin 3) (x : Space 3) := Submodule.span ℝ (symmetricFlatDirections (F (σ j)) x)
    (∀ x ∈ functionExtremePoints F ∩ ball a (R/2),
      T 0 x=T 1 x ∨ T 0 x=T 2 x ∨ T 1 x=T 2 x) →
    T 0 a ≠ T 1 a → T 0 a ≠ T 2 a →
    ∃ ε : ℝ, 0<ε ∧ ε≤R/4 ∧ ∀ x ∈ functionExtremePoints F ∩ ball a ε,
      T 1 x=T 2 x ∧ T 0 x ≠ T 1 x := by
  intro F T pair odd₁ odd₂
  let E := functionExtremePoints F ∩ ball a (R/2)
  have ha : a ∈ E := ⟨atA,mem_ball_self (by positivity)⟩
  have test (j) (x : Space 3) (hx : x ∈ E) :
      finrank ℝ (T j x)=1 ∧ ∀ u : Sphere 3, u.val ∈ T j x ↔ midpointFlat (F (σ j)) x u ((R/2)/2) := by
    apply uniform_chords_on_null_chart i C isOpen_ball zero x hx.1 (by positivity)
    intro y hy
    have norm : ‖y‖ < R/2 := mem_ball_zero_iff.mp hy
    have dist_xa : dist x a < R/2 := hx.2
    change dist (x+y) a<R
    calc
      dist (x+y) a ≤ dist (x+y) x+dist x a := dist_triangle ..
      _ = ‖y‖+dist x a := by simp [dist_eq_norm]
      _ < R := by linarith
  obtain ⟨s,ps,hs⟩ := fixed_pair_of_rank_one ha (F ∘ σ)
    (fun j => continuousOn_univ.mp ((convexOn_chartFunction i (C (σ j))).continuousOn isOpen_univ))
    T (fun j x hx => (test j x hx).1) (fun j x hx => (test j x hx).2) pair odd₁ odd₂
  refine ⟨min s (R/4),lt_min ps (by positivity),min_le_right ..,?_⟩
  rintro x ⟨hx,hb⟩
  exact hs x ⟨⟨hx,ball_subset_ball ((min_le_right s (R/4)).trans (by linarith)) hb⟩,
    ball_subset_ball (min_le_left ..) hb⟩

end AFEquality.RuledQuadric

