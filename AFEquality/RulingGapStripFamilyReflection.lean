/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapStripFamilySheets

/-! Reflection of negative sheets in the original coordinates of the
ruled graph. The reflection sends every negative sheet to a positive
one, preserves the round window, and takes its flat directions and
chords to the reflected flat directions and chords. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric
open scoped Topology

def sheetReflection : Space 3 ≃ₗ[ℝ] Space 3 where
  toFun x := xyz (-(x 0)) (x 1) (-(x 2))
  invFun x := xyz (-(x 0)) (x 1) (-(x 2))
  left_inv x := by ext j; fin_cases j <;> simp
  right_inv x := by ext j; fin_cases j <;> simp
  map_add' x y := by ext j; fin_cases j <;> simp [PiLp.add_apply,add_comm]
  map_smul' a x := by ext j; fin_cases j <;> simp [PiLp.smul_apply]

def reflectParameter (z : ℝ×ℝ) := (-z.1,z.2)

@[simp] theorem sheetReflection_sq (x : Space 3) : sheetReflection (sheetReflection x)=x := sheetReflection.left_inv x

@[simp] theorem sheetReflection_height (x : Space 3) : height (sheetReflection x)= -height x := by
  simp [height,sheetReflection]
  ring

@[simp] theorem sheetReflection_grid (s t : ℝ) : sheetReflection (gridPoint s t)=gridPoint (-s) t := by
  ext i
  fin_cases i <;> simp [sheetReflection,gridPoint]

theorem sheetReflection_distance (x y : Space 3) : dist (sheetReflection x) (sheetReflection y)=dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,Fin.sum_univ_three]
  simp [sheetReflection]
  ring

theorem sheetReflection_ball (p : ℝ×ℝ) (r : ℝ) :
    sheetReflection ⁻¹' ball (gridPoint p.1 p.2) r=ball (gridPoint (-p.1) p.2) r := by
  ext x
  change dist (sheetReflection x) (gridPoint p.1 p.2)<r ↔ dist x (gridPoint (-p.1) p.2)<r
  rw [← sheetReflection_grid,← sheetReflection_distance x (sheetReflection (gridPoint p.1 p.2)),sheetReflection_sq]

@[simp] theorem sheetReflection_projection (x : Space 3) :
    sheetProjection (sheetReflection x)=reflectParameter (sheetProjection x) := by
  ext <;> simp [sheetProjection,reflectParameter,sheetReflection]

theorem sheetReflection_flatDirections (N : Set (Space 3)) (f : Space 3 → ℝ) (x v : Space 3) :
    v ∈ flatDirectionsOn (sheetReflection ⁻¹' N) (f ∘ sheetReflection) x ↔
    sheetReflection v ∈ flatDirectionsOn N f (sheetReflection x) := by
  simp only [flatDirectionsOn,mem_setOf_eq,mem_preimage,Function.comp_apply,map_add,map_sub,map_smul]

theorem sheetReflection_graphRulingDirection (i : Fin 3) (x d : Space 3) :
    graphRulingDirection i (sheetReflection x) (sheetReflection d) ↔ graphRulingDirection i x d := by
  by_cases h : i=0
  · simp [graphRulingDirection,h,sheetReflection]
  · simp [graphRulingDirection,h,sheetReflection]

/-- Positive-sheet data for the reflected potential and reflected
neighborhood, including signed height and the sheet-flat condition at
every point. -/
theorem LocalRuledSheets.reflect {N : Set (Space 3)} {F : Space 3 → ℝ} {η : ℕ → (ℝ×ℝ) → ℝ} {L : ℝ}
    (sheets : LocalRuledSheets N F (-1) η L) :
    LocalRuledSheets (sheetReflection ⁻¹' N) (F ∘ sheetReflection) 1 (fun n z => -η n (reflectParameter z)) L := by
  let W := sheetReflection ⁻¹' N
  have moves : MapsTo reflectParameter (sheetProjection '' W) (sheetProjection '' N) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨sheetReflection x,hx,sheetReflection_projection x⟩
  have cont : Continuous reflectParameter := by unfold reflectParameter; fun_prop
  have sheet (n x) : x ∈ heightSheet W (fun z => -η n (reflectParameter z)) ↔ sheetReflection x ∈ heightSheet N (η n) := by
    change (x∈W ∧ height x= -η n (reflectParameter (sheetProjection x))) ↔
      (sheetReflection x ∈ N ∧ height (sheetReflection x)=η n (sheetProjection (sheetReflection x)))
    rw [sheetReflection_height,sheetReflection_projection]
    simp only [neg_eq_iff_eq_neg]
    rfl
  refine ⟨sheets.comparison_positive,fun n => ((sheets.continuous n).comp cont.continuousOn moves).neg,?_,?_,?_,?_⟩
  · intro n z hz
    simpa using sheets.side n _ (moves hz)
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε pos
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp sheets.small ε pos] with n good z hz
    simpa [Real.dist_eq] using good _ (moves hz)
  · intro n x hx
    obtain ⟨v,nz,rank,line⟩ := sheets.flat n _ ((sheet n x).mp hx)
    refine ⟨sheetReflection v,fun e => nz (sheetReflection.injective (e.trans sheetReflection.map_zero.symm)),?_,?_⟩
    · intro d hd
      obtain ⟨a,eq⟩ := rank _ ((sheetReflection_flatDirections N F x d).mp hd)
      exact ⟨a,by simpa only [sheetReflection_sq,map_smul] using congrArg sheetReflection eq⟩
    · intro a near
      apply (sheet n _).mpr
      simpa only [map_add,map_smul,sheetReflection_sq] using line a (by
        change sheetReflection (x+a • sheetReflection v) ∈ N at near
        simpa only [map_add,map_smul,sheetReflection_sq] using near)
  · intro n x hx z hz
    simpa only [abs_neg] using sheets.compare n _ (moves hx) _ (moves hz)

end AFEquality.Parabolic
