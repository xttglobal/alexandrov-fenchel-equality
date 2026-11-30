/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CompactSlopeVessel
import AFEquality.PositiveTraceOperator
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Compact localization of the slope envelope and selection of regularized
convex gaps with vanishing mixed mass. -/

noncomputable section
namespace AFEquality
open Set Function MeasureTheory Filter
open scoped ContDiff Topology
variable {n m : ℕ}

theorem smooth_compact_plateau {K D : Set (Space n)} (hc : IsCompact K) (op : IsOpen D) (sub : K ⊆ D) :
    ∃ θ : Space n → ℝ, ContDiff ℝ 2 θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ D ∧ (∀ x, 0≤θ x) ∧ ∀ x ∈ K, θ x=1 := by
  obtain ⟨C,cc,cover,inc⟩ := exists_compact_between hc op sub
  obtain ⟨f,sf,cf,rf⟩ := isOpen_interior (s:=C) |>.exists_contDiff_support_eq (n:=2)
  obtain ⟨g,sg,cg,rg⟩ := hc.isClosed.isOpen_compl.exists_contDiff_support_eq (n:=2)
  have pos (x : Space n) : 0 < f x+g x := by
    have fp := (rf (mem_range_self x)).1
    have gp := (rg (mem_range_self x)).1
    by_cases xK : x ∈ K
    · have nz : f x≠0 := (sf.symm ▸ (cover xK) : x ∈ Function.support f)
      exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne fp nz.symm) gp
    · have nz : g x≠0 := (by rw [sg]; exact xK : x ∈ Function.support g)
      exact add_pos_of_nonneg_of_pos fp (lt_of_le_of_ne gp nz.symm)
  let θ := fun x => f x/(f x+g x)
  have support_sub : tsupport θ ⊆ C := by
    apply closure_minimal _ cc.isClosed
    intro x hx
    have nz : x∈Function.support f := by
      intro z
      exact hx (by simp [θ,z])
    exact interior_subset (sf ▸ nz)
  refine ⟨θ,cf.div (cf.add cg) (fun x => (pos x).ne'),cc.of_isClosed_subset (isClosed_tsupport _) support_sub,
    support_sub.trans inc,fun x => div_nonneg (rf (mem_range_self x)).1 (pos x).le,?_⟩
  intro x xK
  have g0 : g x=0 := notMem_support.mp (fun z => (show x ∉ K from (sg.subset z)) xK)
  have fpos := pos x
  simp only [g0,add_zero] at fpos
  simp [θ,g0,fpos.ne']

namespace Extrusion.MixedChartWindow
variable (W : MixedChartWindow (m+1)) (i : Fin (m+2)) (B : Fin m → W.Entry)

theorem mass_first_eqOn {g h : W.Entry} (eq : EqOn g.val h.val W.region) :
    W.mass i (Fin.cons g B)=W.mass i (Fin.cons h B) := by
  let C := W.representative i ∘ Fin.cons g B
  change (bodyChartMeasure i C).restrict (interior W.region) = _
  symm
  apply W.mass_eq_restrict_of_representation
  intro a
  exact Fin.cases ((W.representative_eq i g).trans eq) (fun j => W.representative_eq i (B j)) a

theorem localized_gap_regularization (φ : W.Entry) (θ : Space (m+1) → ℝ) (cont : Continuous θ)
    (hc : HasCompactSupport θ) (inc : tsupport θ ⊆ interior W.region) (zero : W.mass i (Fin.cons φ B) (tsupport θ)=0)
    (P : Set (Space (m+1) →L[ℝ] ℝ)) (cp : IsCompact P) (hit : (tsupport θ ∩ slopeHit W.domain φ.val P).Nonempty)
    (δ : ℕ → ℝ) (pos : ∀ n, 0<δ n) :
    ∃ (w : Space (m+1) → ℝ) (g h : ℕ → W.Entry), Continuous w ∧
      (∀ x ∈ tsupport θ, 0 ≤ w x) ∧
      (∀ x ∈ tsupport θ, w x=0 ↔ x ∈ slopeHit W.domain φ.val P) ∧
      (∀ n, ContDiff ℝ 2 (g n).val) ∧ (∀ n, ContDiff ℝ 2 (h n).val) ∧
      (∀ n x, x∈tsupport θ → |(g n).val x-(h n).val x-w x| ≤ δ n/4) ∧
      ∀ n, (∫ x, θ x*W.traceOperator i B (actualHessian (g n).val) x ∂W.traceMass i B) ≤ δ n := by
  let K := tsupport θ
  let R := chartFunction i (W.representative i φ)
  have cr := convexOn_chartFunction i (W.representative i φ)
  have rep := W.representative_eq i φ
  obtain ⟨H,ch,below,eq⟩ := exists_compact_slope_envelope W.isOpen hc ((inc.trans interior_subset).trans W.subset) φ.property cp hit
  let w := fun x => R x-H x
  let f := (⟨R,cr.subset (subset_univ _) W.convex⟩ : W.Entry)
  have ze : W.mass i (Fin.cons f B) K=0 := by rw [W.mass_first_eqOn i B rep]; exact zero
  obtain ⟨G,sg,cg,tg⟩ := smooth_convex_locallyUniform R cr
  obtain ⟨A,sa,ca,ta⟩ := smooth_convex_locallyUniform H ch
  let G' := fun j => (⟨G j,(cg j).subset (subset_univ _) W.convex⟩ : W.Entry)
  let A' := fun j => (⟨A j,(ca j).subset (subset_univ _) W.convex⟩ : W.Entry)
  have limit := W.smooth_density_tendsto_zero i B f G' (fun j => (sg j).of_le (by decide)) tg.tendstoLocallyUniformlyOn θ cont hc inc ze
  have good (n : ℕ) : ∃ j : ℕ, (∀ x ∈ K, |G j x-A j x-w x| ≤ δ n/4) ∧
      (∫ x, θ x*W.traceOperator i B (actualHessian (G j)) x ∂W.traceMass i B) ≤ δ n := by
    have gp := Metric.tendstoUniformlyOn_iff.mp ((tendstoLocallyUniformly_iff_forall_isCompact.mp tg) K hc) (δ n/8) (div_pos (pos n) (by norm_num))
    have ap := Metric.tendstoUniformlyOn_iff.mp ((tendstoLocallyUniformly_iff_forall_isCompact.mp ta) K hc) (δ n/8) (div_pos (pos n) (by norm_num))
    apply Filter.Eventually.exists (f:=atTop)
    filter_upwards [gp,ap,(tendsto_order.mp limit).2 (δ n) (pos n)] with j gj aj small
    refine ⟨?_,small.le⟩
    intro x hx
    have b := gj x hx
    have a := aj x hx
    rw [Real.dist_eq,abs_lt] at a b
    change |G j x-A j x-(R x-H x)| ≤ _
    exact abs_le.mpr ⟨by linarith [a.1,a.2,b.1,b.2],by linarith [a.1,a.2,b.1,b.2]⟩
  choose j approx small using good
  refine ⟨w,fun n => G' (j n),fun n => A' (j n),(continuousOn_univ.mp (cr.continuousOn isOpen_univ)).sub (continuousOn_univ.mp (ch.continuousOn isOpen_univ)),
    ?_,?_,fun n => (sg _).of_le (by decide),fun n => (sa _).of_le (by decide),approx,small⟩
  · intro x hx
    exact sub_nonneg.mpr ((below x (W.subset (interior_subset (inc hx)))).trans_eq (rep (interior_subset (inc hx))).symm)
  · intro x hx
    change R x-H x=0 ↔ _
    rw [sub_eq_zero,show R x=φ.val x from rep (interior_subset (inc hx)),eq_comm,eq x hx]

end Extrusion.MixedChartWindow
end AFEquality
