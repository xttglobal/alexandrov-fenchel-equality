/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ChordHessianKernelDensity
import AFEquality.ChordHessianKernelConull
import AFEquality.ChordHessianKernelWeak
import AFEquality.HessianCalculus

noncomputable section
namespace AFEquality.ChordHessianKernel
open Set MeasureTheory Filter WallEdge Matrix
open scoped Topology ContDiff

theorem bounded_test {n : ℕ} {f : Space n → ℝ} (cf : Continuous f)
    (cs : HasCompactSupport f) : BoundedBorel f := by
  refine ⟨cf.measurable,?_⟩
  obtain ⟨C,bd⟩ := cs.exists_bound_of_continuousOn cf.continuousOn
  exact ⟨max 0 C,fun x => by
    by_cases hx : x ∈ tsupport f
    · exact (bd x hx).trans (le_max_right ..)
    · simp [image_eq_zero_of_notMem_tsupport hx]⟩

theorem bounded_const (a : ℝ) : BoundedBorel (fun _ : Space 3 => a) :=
  ⟨measurable_const,‖a‖,fun _ => le_rfl⟩

theorem quad_bounded (H : Tensor 3) (v : Space 3) :
    BoundedBorel (fun x => quad (density H x) v) :=
  BoundedBorel.sum _ _ fun i _ => BoundedBorel.sum _ _ fun j _ =>
    (bounded_const (v i*v j)).mul (density_bounded H i j)

theorem integral_density (H : Tensor 3) (i j : Fin 3) {a : Space 3 → ℝ}
    (ba : BoundedBorel a) :
    (∫ x, a x*density H x i j ∂control H) = ∫ᵛ x, a x ∂•(H i j) := by
  conv_rhs => rw [density_rep H i j]
  exact (scalar_density_positive _ _ _ (density_bounded H i j) ba).symm

theorem weighted_order (H : Tensor 3) {O : Set (Space 3)} (op : IsOpen O)
    {a b : Space 3 → ℝ} (ba : BoundedBorel a) (bb : BoundedBorel b)
    (ord : ∀ ζ, TestOn O ζ → (∀ x, 0 ≤ ζ x) →
      (∫ x, ζ x*a x ∂control H) ≤ ∫ x, ζ x*b x ∂control H) :
    ∀ᵐ x ∂(control H).restrict O, a x ≤ b x := by
  have dif : BoundedBorel (fun x => b x-a x) := ⟨bb.1.sub ba.1,bb.2.choose+ba.2.choose,
    fun x => (norm_sub_le ..).trans (add_le_add (bb.2.choose_spec _) (ba.2.choose_spec _))⟩
  apply (nonneg_of_tests (control H) op _ dif ?_).mono
  · exact fun _ h => sub_nonneg.mp h
  · intro ζ h nn
    have z := bounded_test h.1.continuous h.2.1
    simp_rw [mul_sub]
    rw [integral_sub ((z.mul bb).integrable _) ((z.mul ba).integrable _)]
    exact sub_nonneg.mpr (ord ζ h nn)

theorem density_symm (H : Tensor 3) {O : Set (Space 3)} {f : Space 3 → ℝ}
    (op : IsOpen O) (Hf : IsHessianOn H f O) :
    ∀ᵐ x ∂(control H).restrict O, Matrix.IsSymm (density H x) := by
  have ord (i j : Fin 3) := weighted_order H op (density_bounded H i j)
    (density_bounded H j i) (fun ζ h _ => by
      have b := bounded_test h.1.continuous h.2.1
      rw [integral_density H i j b, integral_density H j i b,Hf i j ζ h,Hf j i ζ h,partialD_comm h.1 i j])
  filter_upwards [ae_all_iff.2 (fun i => ae_all_iff.2 (ord i))] with x hx
  exact Matrix.IsSymm.ext (fun i j => le_antisymm (hx j i) (hx i j))

private theorem second_dir_expand {ζ : Space 3 → ℝ} (h : ContDiff ℝ ∞ ζ) (v x : Space 3) :
    dir v (dir v ζ) x = ∑ i, ∑ j, v i*v j*partialD i (partialD j ζ) x := by
  have cf : ContDiff ℝ 2 ζ := h.of_le (by decide)
  have eval (a b : Space 3) : dir a (dir b ζ) x = actualHessian ζ x a b :=
    fderiv_direction ζ cf x a b
  have axisEval (i j : Fin 3) : partialD i (partialD j ζ) x = actualHessian ζ x (axis i) (axis j) :=
    eval _ _
  have basis : ∑ j, v j • axis j = v := by simpa [axis] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  rw [eval]
  simp_rw [axisEval]
  conv_lhs => rw [← basis]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem weak_density (H : Tensor 3) {O : Set (Space 3)} {f ζ : Space 3 → ℝ}
    (cf : Continuous f) (hf : IsHessianOn H f O) (h : TestOn O ζ) (v : Space 3) :
    (∫ x, ζ x*quad (density H x) v ∂control H) = ∫ x, f x*dir v (dir v ζ) x := by
  let m i j (x : Space 3) := ζ x*density H x i j
  let u i j (x : Space 3) := f x*partialD i (partialD j ζ) x
  have b := bounded_test h.1.continuous h.2.1
  have mi (i j) : Integrable (m i j) (control H) := (b.mul (density_bounded H i j)).integrable _
  have ui (i j) : Integrable (u i j) := by
    have k := (h.partialD j).partialD i
    exact (cf.mul k.1.continuous).integrable_of_hasCompactSupport k.2.1.mul_left
  have eq (i j) : (∫ x, m i j x ∂control H) = ∫ x, u i j x := (integral_density H i j b).trans (hf i j ζ h)
  simp_rw [quad,second_dir_expand h.1,Finset.mul_sum,
    show ∀ x i j, ζ x*(v i*v j*density H x i j)=(v i*v j)*m i j x by intros; dsimp [m]; ring,
    show ∀ x i j, f x*(v i*v j*partialD i (partialD j ζ) x)=(v i*v j)*u i j x by intros; dsimp [u]; ring]
  change (∫ x, ∑ i, ∑ j, (v i*v j)*m i j x ∂control H) =
    ∫ x, ∑ i, ∑ j, (v i*v j)*u i j x
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => (mi i j).const_mul _),
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => (ui i j).const_mul _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (mi i j).const_mul _),integral_finsetSum _ (fun j _ => (ui i j).const_mul _)]
  simp_rw [integral_const_mul,eq]

end AFEquality.ChordHessianKernel
