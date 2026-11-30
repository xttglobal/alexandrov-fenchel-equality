/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChartCompactTestBounds
import AFEquality.MixedHessianTrace

/-! A compact cylindrical divergence test. On the cut, its transverse
gradient components are nonnegative in the selected coordinate and zero
in the other transverse coordinate. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set Filter MeasureTheory
open scoped Topology ContDiff

theorem exists_cylindrical_field {D K : Set (Space 3)} (op : IsOpen D) (ck : IsCompact K) (inc : K⊆D)
    (χ : ℝ → ℝ) (cχ : ContDiff ℝ 1 χ) (nn : ∀ t, 0≤χ t)
    (E : ℕ → Set (Space 3)) (width : ∀ n x, x∈E n → x∈D → χ (x 0)≠0 → x∈K)
    {g : Space 3 → ℝ} (sg : tsupport g⊆D) (unit : ∀ x, g x≤1) (plateau : ∀ x∈tsupport g, χ (x 0)=1) :
    ∃ V : Space 3 → ℝ, ContDiff ℝ 1 V ∧ HasCompactSupport V ∧ tsupport V⊆D ∧
      (∀ n x, x∈E n → fderiv ℝ V x (coordinateAxis 1)=0) ∧
      ∀ n x, x∈E n → g x ≤ fderiv ℝ V x (coordinateAxis 2) := by
  obtain ⟨φ,sφ,kφ,supp,one,_⟩ := smooth_window_cutoff ck op inc
  let X (j : Fin 3) : Space 3 →L[ℝ] ℝ := EuclideanSpace.proj j
  let a (x : Space 3) := χ (X 0 x)
  let b (x : Space 3) := φ x * X 2 x
  let V (x : Space 3) := a x*b x
  have ca : ContDiff ℝ 1 a := cχ.comp (X 0).contDiff
  have cb : ContDiff ℝ 1 b := (sφ.of_le (by simp)).mul (X 2).contDiff
  have cV : ContDiff ℝ 1 V := ca.mul cb
  have sb : tsupport b⊆tsupport φ := tsupport_mul_subset_left
  have sV : tsupport V⊆D := tsupport_mul_subset_right.trans (sb.trans supp)
  have grad (x : Space 3) (j : Fin 3) (hj : j≠0) :
      fderiv ℝ V x (coordinateAxis j)=χ (x 0)*fderiv ℝ b x (coordinateAxis j) := by
    have da : fderiv ℝ a x (coordinateAxis j)=0 := by
      have eq := (((cχ.differentiable (by decide)) (X 0 x)).hasFDerivAt.comp x (X 0).hasFDerivAt).fderiv
      change fderiv ℝ (χ ∘ X 0) x (coordinateAxis j)=0
      rw [eq,ContinuousLinearMap.comp_apply]
      have val : X 0 (coordinateAxis j)=0 := by change EuclideanSpace.single j (1:ℝ) 0=0; simp [hj,Ne.symm hj]
      rw [val,map_zero]
    have eq := (((ca.differentiable (by decide)) x).hasFDerivAt.mul ((cb.differentiable (by decide)) x).hasFDerivAt).fderiv
    change fderiv ℝ (a*b) x (coordinateAxis j)=_
    rw [eq]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,da,mul_zero,add_zero,zero_add]
    rfl
  have actual (n x) (xe : x∈E n) (xd : x∈D) (j : Fin 3) (hj : j≠0) :
      fderiv ℝ V x (coordinateAxis j)=χ (x 0)*(if j=2 then 1 else 0) := by
    rw [grad x j hj]
    by_cases hz : χ (x 0)=0
    · simp [hz]
    · have localOne := eventually_nhdsSet_iff_forall.mp one x (width n x xe xd hz)
      have eq : b =ᶠ[𝓝 x] X 2 := localOne.mono fun y hy => by simp [b,hy]
      rw [eq.fderiv_eq,(X 2).fderiv]
      change _*(EuclideanSpace.single j (1:ℝ) 2)=_
      by_cases same : j=2 <;> simp [same,Ne.symm]
  have off (x : Space 3) (hx : x∉D) : fderiv ℝ V x=0 := fderiv_of_notMem_tsupport ℝ (fun h => hx (sV h))
  refine ⟨V,cV,(kφ.mul_right).mul_left,sV,?_,?_⟩
  · intro n x he
    by_cases hd : x∈D
    · simpa using actual n x he hd 1 (by decide)
    · simp [off x hd]
  · intro n x he
    by_cases hd : x∈D
    · rw [actual n x he hd 2 (by decide),if_pos rfl,mul_one]
      by_cases hg : x∈tsupport g
      · rw [plateau x hg]; exact unit x
      · rw [image_eq_zero_of_notMem_tsupport hg]; exact nn _
    · simp [off x hd,image_eq_zero_of_notMem_tsupport (fun h => hd (sg h))]

end AFEquality.Extrusion.MixedChartWindow
