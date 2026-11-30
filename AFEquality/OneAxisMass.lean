/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SlopeBoxMass
import AFEquality.EuclideanChartMass
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Alexandrov mass estimates when a convex potential depends on only one
coordinate. The transverse slope bounds are independent of its amplitude. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal RealInnerProductSpace Topology

/-- A missing coordinate forces the slope image into a proper subspace. -/
theorem mongeAmpereMass_zero_of_constant_axis {n : ℕ} {Ω D : Set (Space n)} (op : IsOpen Ω) (inc : D⊆Ω)
    (a : Fin n) (f : Space n → ℝ)
    (constant : ∀ x ∈ D, ∀ t : ℝ, x+t • EuclideanSpace.single a 1∈Ω → f (x+t • EuclideanSpace.single a 1)=f x) :
    mongeAmpereMass Ω D f=0 := by
  let V := LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) a)
  have proper : V≠⊤ := by
    intro full
    have member : EuclideanSpace.single a (1:ℝ)∈V := full ▸ Submodule.mem_top
    change EuclideanSpace.single a (1:ℝ) a=0 at member
    simpa using member
  have sub : {p : Space n | innerSL ℝ p∈subgradientImage Ω D f} ⊆ V := by
    rintro p ⟨x,hx,hp⟩
    obtain ⟨r,hr,ball⟩ := Metric.isOpen_iff.mp op x (inc hx)
    have side (t : ℝ) (ht : |t| < r) : t*p a ≤ 0 := by
      have mem : x+t • EuclideanSpace.single a 1∈Ω := ball (by
        rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
        simpa using ht)
      have q := hp _ mem
      rw [constant x hx t mem] at q
      simp only [add_sub_cancel_left,map_smul,innerSL_apply_apply,EuclideanSpace.inner_single_right,
        conj_trivial,one_mul,smul_eq_mul] at q
      linarith
    have small : |r/2|<r := by rw [abs_of_pos (half_pos hr)]; linarith
    have plus := side (r/2) small
    have minus := side (-(r/2)) (by rwa [abs_neg])
    change p a=0
    have product : (r/2)*p a=0 := by rw [neg_mul] at minus; linarith
    exact (mul_eq_zero.mp product).resolve_left (half_pos hr).ne'
  rw [mongeAmpereMass,Measure.real,measure_mono_null sub (Measure.addHaar_submodule volume V proper),ENNReal.toReal_zero]

variable (W : MixedChartWindow 3)

/-- The mass of t*A+G grows at most linearly, for arbitrary convex G and
a convex A that is constant on fibers of a single coordinate. -/
theorem mongeAmpereMass_one_axis_growth (a : Fin 3) (A G : W.Entry) {D : Set (Space 3)} (inc : D⊆W.region)
    (depends : ∀ x ∈ W.domain, ∀ y ∈ W.domain, x a=y a → A.val x=A.val y) :
    ∃ C : ℝ, 0≤C ∧ ∀ t : ℝ, 0≤t →
        mongeAmpereMass W.domain D (fun x => t*A.val x+G.val x) ≤ C*(t+1) := by
  obtain ⟨r,hr,big⟩ := W.compact.exists_cthickening_subset_open W.isOpen W.subset
  let K := cthickening r W.region
  have ck : IsCompact K := W.compact.cthickening
  obtain ⟨ma,ba⟩ := ck.exists_bound_of_continuousOn ((A.property.continuousOn W.isOpen).mono big)
  obtain ⟨mg,bg⟩ := ck.exists_bound_of_continuousOn ((G.property.continuousOn W.isOpen).mono big)
  let M := |ma|+|mg|
  let P := 2*M/r
  have pos : 0≤P := by dsimp [P,M]; positivity
  have unit : r*P = 2*M := by dsimp [P]; field_simp
  have absA (x) (hx : x∈K) : |A.val x| ≤ M := by
    have l := ba x hx
    rw [Real.norm_eq_abs] at l
    dsimp [M]; linarith [le_abs_self ma,abs_nonneg mg]
  have absG (x) (hx : x∈K) : |G.val x| ≤ M := by
    have l := bg x hx
    rw [Real.norm_eq_abs] at l
    dsimp [M]; linarith [le_abs_self mg,abs_nonneg ma]
  refine ⟨8*P^3,by positivity,?_⟩
  intro t ht
  let bounds (j : Fin 3) := if j=a then P*(t+1) else P
  have product : (∏ j, 2*bounds j)=8*P^3*(t+1) := by
    fin_cases a <;> simp [bounds,Fin.prod_univ_three] <;> ring
  rw [← product]
  apply mongeAmpereMass_le_box hr bounds (fun j => by dsimp [bounds]; split <;> positivity)
  intro x hx j z hz
  have hxK : x∈K := self_subset_cthickening _ (inc hx)
  let y := x+z • EuclideanSpace.single j 1
  have hzabs : |z|=r := by rcases hz with h|h <;> simp_all [abs_of_pos hr]
  have hy : y∈K := closedBall_subset_cthickening (inc hx) r (by
    rw [mem_closedBall,dist_eq_norm,show y-x=z • EuclideanSpace.single j 1 by dsimp [y]; abel,
      norm_smul,Real.norm_eq_abs,hzabs]
    simp)
  refine ⟨big hy,?_⟩
  have Agap : A.val y-A.val x ≤ 2*M := by linarith [(abs_le.mp (absA y hy)).2,(abs_le.mp (absA x hxK)).1]
  have Ggap : G.val y-G.val x ≤ 2*M := by linarith [(abs_le.mp (absG y hy)).2,(abs_le.mp (absG x hxK)).1]
  change t*A.val y+G.val y-(t*A.val x+G.val x) ≤ r*bounds j
  by_cases same : j=a
  · rw [show bounds j=P*(t+1) by simp [bounds,same],← mul_assoc,unit]
    nlinarith only [mul_le_mul_of_nonneg_left Agap ht,Ggap]
  · have freeze : A.val y=A.val x := depends y (big hy) x (big hxK) (by simp [y,PiLp.add_apply,PiLp.smul_apply,same,Ne.symm same])
    rw [show bounds j=P by simp [bounds,same],unit,freeze]
    linarith only [Ggap]

end AFEquality.Extrusion.MixedChartWindow
