/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NullExtremeInteriorPencilTransferTests
import AFEquality.NullExtremeInteriorPencil

/-! A rank-one stress in the original coordinates determines the rank-one fibre
density of a positive pencil under the chart disintegration. -/

noncomputable section
namespace AFEquality.NullExtremeInterior.PencilTransfer
open Set MeasureTheory Matrix WallEdge
open scoped Matrix

private def perp (v : Fin 2 → ℝ) : Fin 2 → ℝ := ![-v 1,v 0]

private theorem factor {E : Matrix2} (psd : E.PosSemidef) (tr : 0<E.trace) (u : Fin 2 → ℝ)
    (nz : u≠0) (q : star (perp u) ⬝ᵥ (E *ᵥ perp u)=0) :
    ∃ r>0, ∀ i j, E i j=r*u i*u j := by
  have ker := (psd.dotProduct_mulVec_zero_iff _).mp q
  have k0 := congrFun ker 0
  have k1 := congrFun ker 1
  have sy : E 1 0=E 0 1 := by simpa using congrFun (congrFun psd.isHermitian.eq 0) 1
  simp [perp,Matrix.mulVec,dotProduct,Fin.sum_univ_two,sy] at k0 k1
  have pos : 0<u 0^2+u 1^2 := by
    by_contra! hn
    have z0 : u 0=0 := by nlinarith [sq_nonneg (u 1),sq_nonneg (u 0)]
    have z1 : u 1=0 := by nlinarith [sq_nonneg (u 1),sq_nonneg (u 0)]
    apply nz; funext i; fin_cases i <;> assumption
  refine ⟨E.trace/(u 0^2+u 1^2),div_pos tr pos,?_⟩
  let r := E.trace/(u 0^2+u 1^2)
  have h00 : E 0 0=r*u 0*u 0 := by
    simp only [r,Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply]
    field_simp [ne_of_gt pos]; linear_combination -(u 1)*k0-(u 0)*k1
  have h01 : E 0 1=r*u 0*u 1 := by
    simp only [r,Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply]
    field_simp [ne_of_gt pos]; linear_combination (u 0)*k0-(u 1)*k1
  have h11 : E 1 1=r*u 1*u 1 := by
    simp only [r,Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply]
    field_simp [ne_of_gt pos]; linear_combination (u 1)*k0+(u 0)*k1
  have h10 : E 1 0=r*u 1*u 0 := by rw [sy,h01]; ring
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact h00 | exact h01 | exact h10 | exact h11

variable {X : Type*} [MeasurableSpace X]

/-- The equality of chart distributions, a positive pencil, and strict trace identify the full fibre density. -/
theorem outer_of_tests {O : Set (Space 3)} (op : IsOpen O) (γ : Measure X) (τ : Measure (Space 3))
    (T : X → Space 3) (mt : Measurable T) (lands : ∀ᵐ z ∂γ, T z∈O)
    (E : X → Matrix2) (me : ∀ i j, Measurable (fun z => E z i j)) (ie : ∀ i j, Integrable (fun z => E z i j) γ)
    (positive : ∀ᵐ z ∂γ, (E z).PosSemidef ∧ 0<(E z).trace)
    (v : Space 3 → Fin 2 → ℝ) (bv : ∀ i, BoundedBorel (fun x => v x i))
    (R : Space 3 → ℝ) (mr : Measurable R) (ir : Integrable R τ)
    (tested : ∀ ζ, TestOn O ζ → ∀ i j,
      (∫ z, ζ (T z)*E z i j ∂γ) = ∫ x, ζ x*(R x*v x i*v x j) ∂τ) :
    ∀ᵐ z ∂γ, ∃ r>0, ∀ i j, E z i j=r*v (T z) i*v (T z) j := by
  have test (i j : Fin 2) (g : Space 3 → ℝ) (bg : BoundedBorel g) :
      (∫ z, g (T z)*E z i j ∂γ) = ∫ x in O, g x*(R x*v x i*v x j) ∂τ := by
    let h := O.indicator g
    have bh : BoundedBorel h := ⟨bg.1.indicator op.measurableSet,bg.2.choose,fun x => by
      by_cases hx : x∈O
      · simpa [h,hx] using bg.2.choose_spec x
      · simpa [h,hx] using (norm_nonneg (g x)).trans (bg.2.choose_spec x)⟩
    have iD := (ir.mul_bdd (bv i).1.aestronglyMeasurable (ae_of_all _ (bv i).2.choose_spec)).mul_bdd
      (bv j).1.aestronglyMeasurable (ae_of_all _ (bv j).2.choose_spec)
    have eq := extend_chart_tests op γ τ T mt _ _ (me i j) ((mr.mul (bv i).1).mul (bv j).1)
      (ie i j) iD (fun ζ ts => tested ζ ts i j) h bh (fun x hx => indicator_of_notMem hx _)
    calc
      _ = ∫ z, h (T z)*E z i j ∂γ := integral_congr_ae (lands.mono fun z hz => by simp [h,hz])
      _ = _ := eq
      _ = _ := by rw [←integral_indicator op.measurableSet]; apply integral_congr_ae
                  filter_upwards with x; by_cases hx : x∈O <;> simp [h,hx]
  let n (i : Fin 2) (x : Space 3) := perp (v x) i
  have bn (i : Fin 2) : BoundedBorel (n i) := by
    fin_cases i
    · exact ⟨(bv 1).1.neg,(bv 1).2.imp fun _ h x => by simpa [n,perp] using h x⟩
    · exact bv 0
  let h (i j : Fin 2) (x : Space 3) := n i x*n j x
  have bh (i j : Fin 2) : BoundedBorel (h i j) := (bn i).mul (bn j)
  let q (z : X) := ∑ i, ∑ j, h i j (T z)*E z i j
  have term (i j : Fin 2) : Integrable (fun z => h i j (T z)*E z i j) γ := (ie i j).bdd_mul ((bh i j).1.comp mt).aestronglyMeasurable
    (ae_of_all γ fun z => (bh i j).2.choose_spec (T z))
  have qi : Integrable q γ := integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => term i j
  have qq (z : X) : q z=star (perp (v (T z))) ⬝ᵥ (E z *ᵥ perp (v (T z))) := by
    simp [q,h,n,perp,dotProduct,Matrix.mulVec,Fin.sum_univ_two]; ring
  have ti (i j : Fin 2) : Integrable (fun x => h i j x*(R x*v x i*v x j)) (τ.restrict O) := by
    apply Integrable.restrict
    exact ((ir.mul_bdd (bv i).1.aestronglyMeasurable (ae_of_all _ (bv i).2.choose_spec)).mul_bdd
      (bv j).1.aestronglyMeasurable (ae_of_all _ (bv j).2.choose_spec)).bdd_mul
      (bh i j).1.aestronglyMeasurable (ae_of_all _ (bh i j).2.choose_spec)
  have vanish : ∫ z, q z ∂γ=0 := by
    unfold q
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => term i j)]
    simp_rw [integral_finsetSum _ (fun j _ => term _ j),test _ _ _ (bh _ _)]
    simp_rw [← integral_finsetSum _ (fun j _ => ti _ j)]
    rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => ti i j)]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    simp [h,n,perp,Fin.sum_univ_two]; ring
  have qzero := (integral_eq_zero_iff_of_nonneg_ae (positive.mono fun z hz => (qq z).symm ▸ hz.1.dotProduct_mulVec_nonneg _) qi).mp vanish
  let Z := {x | v x 0=0 ∧ v x 1=0}
  have mz : MeasurableSet Z := (measurableSet_eq_fun (bv 0).1 measurable_const).inter (measurableSet_eq_fun (bv 1).1 measurable_const)
  let g := Z.indicator (fun _ => (1:ℝ))
  have bg : BoundedBorel g := ⟨measurable_const.indicator mz,1,fun x => by by_cases hx : x∈Z <;> simp [g,hx]⟩
  have kill (i : Fin 2) : (∫ z, g (T z)*E z i i ∂γ)=0 := by
    rw [test _ _ _ bg]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    by_cases hx : x∈Z
    · fin_cases i <;> simp [g,hx,hx.1,hx.2]
    · simp [g,hx]
  have gi (i : Fin 2) : Integrable (fun z => g (T z)*E z i i) γ := (ie i i).bdd_mul (bg.1.comp mt).aestronglyMeasurable (ae_of_all γ fun z => bg.2.choose_spec (T z))
  let f (z : X) := g (T z)*E z 0 0+g (T z)*E z 1 1
  have fi : Integrable f γ := (gi 0).add (gi 1)
  have fv : (∫ z, f z ∂γ)=0 := by simp [f,integral_add (gi 0) (gi 1),kill]
  have same (z : X) : f z=g (T z)*(E z).trace := by simp [f,Matrix.trace,Fin.sum_univ_two,mul_add]
  have nn : ∀ᵐ z ∂γ, 0≤f z := positive.mono fun z hz => by
    rw [same]; apply mul_nonneg _ hz.2.le
    by_cases hh : T z∈Z <;> simp [g,hh]
  have zero := (integral_eq_zero_iff_of_nonneg_ae nn fi).mp fv
  filter_upwards [positive,qzero,zero] with z hp qz fz
  have notin : T z∉Z := by
    intro inside
    have h := same z
    simp [g,inside] at h
    exact hp.2.ne' (h.symm.trans fz)
  have nz : v (T z)≠0 := fun he => notin ⟨congrFun he 0,congrFun he 1⟩
  exact factor hp.1 hp.2 _ nz ((qq z).symm.trans qz)

end AFEquality.NullExtremeInterior.PencilTransfer
