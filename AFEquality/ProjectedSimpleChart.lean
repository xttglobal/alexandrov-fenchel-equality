/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FacetTranslationGluing

noncomputable section
namespace AFEquality.FacetMatrix
open Set Filter
open scoped Pointwise RealInnerProductSpace Topology
universe v
variable {n : ℕ} {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- Normalizing the tight rows of a centered simple halfspace presentation
produces an irredundant unit-normal chart for exactly the same body. -/
theorem chart_of_raw_presentation (K : Body n) (w : ι → Space n) (a : ι → ℝ)
    (positive : ∀ j, 0 < a j) (present : (K : Set _) = supportRegion w a)
    (poly : IsPolytope K) (centered : (0 : Space n) ∈ interior (K : Set _))
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Bijective (fun y : Space n => fun i : activeSet w a x => ⟪w i,y⟫)) :
    ∃ (κ : Type v) (ft : Fintype κ) (de : DecidableEq κ)
      (A : @SimpleFacetChart n κ ft de), A.body = K := by
  classical
  let J := {j // h K (w j) = a j}
  let v := fun j : J => w j.val
  let b := fun j : J => a j.val
  have original : (K : Set _) = supportRegion v b := supportRegion_tight K w a positive present
  have raw := (tight_presentation_simple K w a present simple).2
  have ne (j : J) : v j ≠ 0 := by
    intro eq
    have e := j.property
    change h K (v j) = b j at e
    have p := positive j.val
    have zero : h K (0 : Space n) = 0 := by simpa using h_smul_normal K (0 : Space n) (c := 0) le_rfl
    rw [eq,zero] at e
    exact (show 0 < b j from p).ne e
  let c := fun j : J => ‖v j‖⁻¹
  have pos (j : J) : 0 < c j := inv_pos.mpr (norm_pos_iff.mpr (ne j))
  let u := fun j : J => (⟨c j • v j,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pos j)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (ne j)))⟩ : Sphere n)
  let h' := fun j : J => h K (u j).val
  have scale (j : J) : h' j = c j*b j :=
    (h_smul_normal K (v j) (pos j).le).trans (congrArg (c j * ·) j.property)
  have hpr : (K : Set _) = supportRegion (fun j => (u j).val) h' := by
    rw [original]
    ext x
    constructor <;> intro h j
    · change ⟪c j • v j,x⟫ ≤ h' j
      rw [real_inner_smul_left,scale]
      exact mul_le_mul_of_nonneg_left (h j) (pos j).le
    · have e := h j
      change ⟪c j • v j,x⟫ ≤ h' j at e
      rw [real_inner_smul_left,scale] at e
      exact (mul_le_mul_iff_right₀ (pos j)).mp e
  have hs (x) (hx : x ∈ (K : Set (Space n)).extremePoints ℝ) :
      Function.Bijective (fun y : Space n => fun j : activeSet (fun k => (u k).val) h' x => ⟪(u j).val,y⟫) := by
    have eq : activeSet (fun j => (u j).val) h' x = activeSet v b x := by
      ext j
      simp only [activeSet,Finset.mem_filter,Finset.mem_univ,true_and]
      change ⟪c j • v j,x⟫ = h' j ↔ _
      rw [real_inner_smul_left,scale,mul_right_inj' (pos j).ne']
    rw [eq]
    constructor
    · intro y z same
      apply (raw x hx).1
      exact funext fun j => (mul_right_inj' (pos j).ne').mp (by
        have h := congrFun same j
        change ⟪c j • v j,y⟫ = ⟪c j • v j,z⟫ at h
        simpa only [real_inner_smul_left] using h)
    · intro s
      obtain ⟨y,hy⟩ := (raw x hx).2 (fun j => s j / c j)
      refine ⟨y,funext fun j => ?_⟩
      change ⟪c j • v j,y⟫ = s j
      rw [real_inner_smul_left,show ⟪v j,y⟫ = s j/c j from congrFun hy j]
      field_simp [(pos j).ne']
  have hu : Function.Injective u := by
    have inj := (tight_presentation_simple K (fun j => (u j).val) h' hpr hs).1
    intro j k same
    have e := inj (a₁ := ⟨j,rfl⟩) (a₂ := ⟨k,rfl⟩) (congrArg Subtype.val same)
    exact congrArg Subtype.val e
  exact ⟨J,inferInstance,inferInstance,⟨K,poly,centered,u,hu,hpr,hs⟩,rfl⟩

/-- Translating a projected face by one of its relative-interior points gives
the intersection of the ambient halfspaces restricted to the tangent plane.
The induced active normal equations at each vertex are again bijective. -/
theorem SimpleFacetChart.projected_chart (A : SimpleFacetChart (n+1) ι) (i : ι) :
    ∃ (z : Space n) (κ : Type v) (ft : Fintype κ) (de : DecidableEq κ)
      (F : @SimpleFacetChart n κ ft de), F.body = projectedFace A.body (A.normal i) + pointBody z := by
  classical
  let K := A.body
  let u := A.normal
  let π := tangentCoordinates (u i)
  let J := {j : ι // j ≠ i}
  obtain ⟨y,yi,strict⟩ := exists_relative_interior_point K (fun j => (u j).val) (A.heights K)
    A.present (fun x hx => (A.simple x hx).2) i rfl
  let w := fun j : J => π (u j).val
  let b := fun j : J => h K (u j).val - ⟪(u j).val,y⟫
  let Q := projectedFace K (u i) + pointBody (-(π y))
  have positive (j : J) : 0 < b j := sub_pos.mpr (strict j j.property)
  let g : Space (n+1) →ᴬ[ℝ] Space n :=
    (LinearMap.toContinuousLinearMap π).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ (π y)
  have image : (Q : Set (Space n)) = g '' exposedFace K (u i).val := by
    ext z
    constructor
    · rintro ⟨p,hp,_,rfl,rfl⟩
      rw [coe_projectedFace_eq_image_tangentCoordinates] at hp
      obtain ⟨x,hx,rfl⟩ := hp
      exact ⟨x,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      refine ⟨π x,?_, -π y,rfl,rfl⟩
      change π x ∈ (projectedFace K (u i) : Set _)
      rw [coe_projectedFace_eq_image_tangentCoordinates]
      exact ⟨x,hx,rfl⟩
  have chart (x : Space (n+1)) (xi : ⟪(u i).val,x⟫ = h K (u i).val) (j : J) :
      ⟪w j,g x⟫ = ⟪(u j).val,x⟫ - ⟪(u j).val,y⟫ := by
    change ⟪π (u j).val, π x-π y⟫ = _
    rw [inner_sub_right,tangentCoordinates_inner,tangentCoordinates_inner,xi,yi]
    change ⟪(u j).val,x⟫ - _ * h K (u i).val - (⟪(u j).val,y⟫ - _ * h K (u i).val) = _
    ring
  have pr : (Q : Set _) = supportRegion w b := by
    rw [image]
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩ j
      rw [chart x hx.2 j]
      exact sub_le_sub_right (le_support K (innerSL ℝ (u j).val) hx.1) _
    · intro hz
      obtain ⟨x,xn,xt⟩ := SimpleFacetChart.exists_normal_tangent_coordinates (u i) (h K (u i).val) (z+π y)
      have gx : g x = z := by change π x-π y=z; rw [xt]; abel
      refine ⟨x,⟨?_,xn⟩,gx⟩
      change x ∈ (K : Set _)
      rw [A.present]
      intro j
      by_cases eq : j=i
      · subst j; exact xn.le
      · let k : J := ⟨j,eq⟩
        have bound := hz k
        rw [← gx,chart x xn k] at bound
        exact (sub_le_sub_iff_right _).mp bound
  have center : (0 : Space n) ∈ interior (Q : Set _) := by
    rw [pr]
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.eventually_all.2
    intro j
    have H : ∀ᶠ z : Space n in 𝓝 0, ⟪w j,z⟫ < b j :=
      (isOpen_lt (show Continuous (fun z => ⟪w j,z⟫) by fun_prop) continuous_const).mem_nhds (by simpa using positive j)
    exact H.mono fun _ hz => hz.le
  have hsimple (z) (hz : z ∈ (Q : Set (Space n)).extremePoints ℝ) :
      Function.Bijective (fun v : Space n => fun j : activeSet w b z => ⟪w j,v⟫) := by
    rw [image] at hz
    have F := isExposed_exposedFace K (u i).val
    obtain ⟨x,hx,rfl⟩ := surjOn_extremePoints_image g (F.isCompact K.isCompact) hz
    let I := activeSet (fun j => (u j).val) (A.heights K) x
    let J' := activeSet w b (g x)
    have active (j : J) : j ∈ J' ↔ j.val ∈ I := by
      simp only [I,J',activeSet,Finset.mem_filter,Finset.mem_univ,true_and]
      rw [chart x hx.1.2 j]
      exact sub_left_inj
    have ai : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx.1.2⟩
    have bij := A.simple x (F.isExtreme.extremePoints_subset_extremePoints hx)
    constructor
    · intro v₁ v₂ eq
      obtain ⟨p,pn,pt⟩ := SimpleFacetChart.exists_normal_tangent_coordinates (u i) 0 v₁
      obtain ⟨q,qn,qt⟩ := SimpleFacetChart.exists_normal_tangent_coordinates (u i) 0 v₂
      have same : p=q := by
        apply bij.1
        funext k
        by_cases ei : k.val=i
        · change ⟪(u k).val,p⟫ = ⟪(u k).val,q⟫
          rw [ei,pn,qn]
        · let j : J := ⟨k.val,ei⟩
          have e := congrFun eq (⟨j,(active j).mpr k.property⟩ : J')
          change ⟪π (u j).val,v₁⟫ = ⟪π (u j).val,v₂⟫ at e
          rw [← pt,← qt,tangentCoordinates_inner,tangentCoordinates_inner,pn,qn] at e
          simpa using e
      exact pt.symm.trans ((congrArg π same).trans qt)
    · intro s
      let d := fun k : I => if h : k.val=i then (0:ℝ) else
        s ⟨⟨k.val,h⟩,(active ⟨k.val,h⟩).mpr k.property⟩
      obtain ⟨p,hp⟩ := bij.2 d
      have pn : ⟪(u i).val,p⟫ = 0 := by simpa [d] using congrFun hp (⟨i,ai⟩ : I)
      refine ⟨π p,funext fun j => ?_⟩
      change ⟪π (u j.val).val,π p⟫ = s j
      rw [tangentCoordinates_inner,pn,mul_zero,sub_zero]
      have hh := congrFun hp (⟨j.val.val,(active j.val).mp j.property⟩ : I)
      simpa [d,j.val.property] using hh
  exact ⟨-(π y),chart_of_raw_presentation Q w b positive pr
    ((projectedFace_isPolytope A.poly _).add (isPolytope_pointBody _)) center hsimple⟩

end AFEquality.FacetMatrix
