/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledQuadricNormalForm
import AFEquality.RuledQuadricTransversals

/-! The homogeneous determinant quadric of three skew projective lines and its
positive affine chart at an arbitrary finite point. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Set Metric Module Parabolic

def splitForm (p : Homogeneous) := p.2*p.1 2 - p.1 0*p.1 1

/-- Arrange the two columns of a two-by-two matrix as homogeneous coordinates. -/
def matrixCoordinates : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ₗ[ℝ] Homogeneous where
  toFun p := (xyz p.1.2 p.2.1 p.1.1,p.2.2)
  invFun p := ((p.1 2,p.1 0),(p.1 1,p.2))
  left_inv p := by ext <;> simp
  right_inv p := by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> simp
  map_add' p q := by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> simp [PiLp.add_apply]
  map_smul' k p := by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> simp [PiLp.smul_apply]

/-- All lines meeting a triple of skew lines belong to a single split quadric.
The homogeneous equation is a determinant in one fixed system of coordinates. -/
theorem split_form_of_skew {U V W : Submodule ℝ Homogeneous}
    (uv : IsCompl U V) (uw : IsCompl U W) (vw : IsCompl V W) (rank : finrank ℝ W=2) :
    ∃ M : Transformation, (∀ x ∈ (U : Set _) ∪ V ∪ W, splitForm (M x)=0) ∧
      ∀ P : Submodule ℝ Homogeneous, finrank ℝ P=2 →
        (∃ x ∈ P, x ∈ U ∧ x ≠ 0) → (∃ x ∈ P, x ∈ V ∧ x ≠ 0) → (∃ x ∈ P, x ∈ W ∧ x ≠ 0) →
        ∀ x ∈ P, splitForm (M x)=0 := by
  let J := skewFrame U V W uv uw vw
  let A : W ≃ₗ[ℝ] ℝ × ℝ := LinearEquiv.ofFinrankEq _ _ (by simp [rank,finrank_prod])
  let M := J.trans ((A.prodCongr A).trans matrixCoordinates)
  have det (x : Homogeneous) :
      splitForm (M x) = (A (J x).2).2 * (A (J x).1).1 - (A (J x).1).2 * (A (J x).2).1 := by
    simp [M,splitForm,matrixCoordinates]
  refine ⟨M,?_,?_⟩
  · rintro x ((hx|hx)|hx)
    · rw [det,(skewFrame_left uv uw vw).mpr hx,map_zero]
      simp
    · rw [det,(skewFrame_right uv uw vw).mpr hx,map_zero]
      simp
    · have eq : J x = (⟨x,hx⟩,⟨x,hx⟩) := skewFrame_diagonal uv uw vw ⟨x,hx⟩
      rw [det,eq]
      ring
  · intro P dim hu hv hw x hx
    obtain ⟨c,_,sub⟩ := skew_transversal uv uw vw P dim hu hv hw
    have mem : J x ∈ (ℝ ∙ c).prod (ℝ ∙ c) := sub ▸ (Submodule.mem_map_of_mem hx : J x ∈ P.map J.toLinearMap)
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp mem.1
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp mem.2
    rw [det,← ha,← hb,map_smul,map_smul]
    simp
    ring

/-- Shear the two rows and columns; this preserves the determinant while
moving the affine horizon away from a chosen point. -/
def changeHorizon (k l : ℝ) : Transformation where
  toFun p := (xyz (p.1 0+l*p.1 2) (p.1 1+k*p.1 2) (p.1 2),p.2+k*p.1 0+l*p.1 1+k*l*p.1 2)
  invFun p := (xyz (p.1 0-l*p.1 2) (p.1 1-k*p.1 2) (p.1 2),p.2-k*p.1 0-l*p.1 1+k*l*p.1 2)
  left_inv p := by
    ext i <;> try fin_cases i
    all_goals simp <;> ring
  right_inv p := by
    ext i <;> try fin_cases i
    all_goals simp <;> ring
  map_add' p q := by
    ext i <;> try fin_cases i
    all_goals simp [PiLp.add_apply] <;> ring
  map_smul' c p := by
    ext i <;> try fin_cases i
    all_goals simp [PiLp.smul_apply] <;> ring

theorem splitForm_changeHorizon (k l : ℝ) (p : Homogeneous) :
    splitForm (changeHorizon k l p) = splitForm p := by
  simp [splitForm,changeHorizon]
  ring

private theorem exists_horizon {p : Homogeneous} (nz : p ≠ 0) : ∃ k l : ℝ, (changeHorizon k l p).2 ≠ 0 := by
  by_contra! all
  have h₀ := all 0 0
  have h₁ := all 1 0
  have h₂ := all 0 1
  have h₃ := all 1 1
  simp [changeHorizon] at h₀ h₁ h₂ h₃
  apply nz
  refine Prod.ext ?_ h₀
  ext i
  fin_cases i <;> simp <;> linarith

def rescale (s : ℝ) (hs : s ≠ 0) : Transformation where
  toFun p := s • p
  invFun p := s⁻¹ • p
  left_inv p := by simp [smul_smul,hs]
  right_inv p := by simp [smul_smul,hs]
  map_add' _ _ := smul_add ..
  map_smul' _ _ := smul_comm ..

theorem splitForm_rescale (s : ℝ) (hs : s ≠ 0) (p : Homogeneous) :
    splitForm (rescale s hs p)=s^2*splitForm p := by
  simp [rescale,splitForm,PiLp.smul_apply]
  ring

theorem height_splitForm (L : Transformation) {y : Space 3} (hy : y ∈ domain L) :
    height (chart L y) = splitForm (L (y,1)) / (weight L y)^2 := by
  change 0 < weight L y at hy
  simp [height,chart,splitForm,PiLp.smul_apply]
  change (weight L y)⁻¹ * _ - _ = (weight L y * _ - _) / _
  field_simp [hy.ne']

/-- Obtain the standard graph at every finite point of a quadric in the
homogeneous determinant orbit, including a point on the initial chart horizon. -/
theorem normal_form_at_split (M : Transformation) (a : Space 3) (ha : splitForm (M (a,1))=0) :
    ∃ (N : Transformation) (r c : ℝ), 0<r ∧ 0<c ∧ ball a r ⊆ domain N ∧
      weight N a=1 ∧ chart N a=0 ∧ ∀ y ∈ ball a r,
        height (chart N y)= c*splitForm (M (y,1)) / (weight N y)^2 := by
  have nz : M (a,1) ≠ 0 := fun e => by
    have h := congrArg Prod.snd (M.map_eq_zero_iff.mp e)
    norm_num at h
  obtain ⟨k,l,h⟩ := exists_horizon nz
  let L := M.trans (changeHorizon k l)
  let s := (weight L a)⁻¹
  have hs : s ≠ 0 := inv_ne_zero h
  let B := L.trans (rescale s hs)
  have wa : weight B a=1 := inv_mul_cancel₀ h
  have pos : a ∈ domain B := by change 0 < weight B a; simp [wa]
  let p := chart B a
  let N := B.trans (shear (p 0) (p 1))
  have det (y : Space 3) : splitForm (B (y,1)) = s^2*splitForm (M (y,1)) := by
    change splitForm (rescale s hs (changeHorizon k l (M (y,1)))) = _
    rw [splitForm_rescale,splitForm_changeHorizon]
  have zero : height p=0 := by rw [show height p=_ from height_splitForm B pos,det,ha,mul_zero,zero_div]
  have w (y : Space 3) (hy : y ∈ domain B) : weight N y=weight B y := (weight_trans B _ hy).trans (mul_one _)
  obtain ⟨r,hr,inc⟩ := isOpen_iff.mp (open_domain B) a pos
  have sub : ball a r ⊆ domain N := fun y hy => by
    change 0<weight N y
    rw [w y (inc hy)]
    exact inc hy
  refine ⟨N,r,s^2,hr,sq_pos_of_ne_zero hs,sub,(w a pos).trans wa,?_,?_⟩
  · rw [show chart N a=_ from chart_trans B _ pos,chart_shear]
    change xyz (p 0-p 0) (p 1-p 1) (p 2-p 0*p 1-p 1*p 0+p 0*p 1)=0
    change p 2-p 0*p 1=0 at zero
    ext i
    fin_cases i <;> simp <;> linarith
  · intro y hy
    rw [show chart N y=_ from chart_trans B _ (inc hy),height_shear,height_splitForm B (inc hy),det,w y (inc hy)]

end AFEquality.RuledQuadric

