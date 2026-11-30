/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SheetBendSelection
import AFEquality.RulingGapWidth
import AFEquality.RuledSlopeCoordinates
import Mathlib.Topology.Order.ProjIcc

/-! Transverse bend selection from flat directions on the ruled piece. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter
open scoped Topology
variable {Ω N : Set (Space 3)} {g : Space 3 → ℝ}

private theorem transverse_change (s t r : ℝ) :
    gridPoint s (t+r) - gridPoint s t = r • probe s := by
  ext j
  fin_cases j <;> simp [gridPoint,probe,PiLp.sub_apply,PiLp.smul_apply] <;> ring

/-- Every symmetric transverse interval of the double entry has a
bend at its center. Equality would put both endpoints in one supporting contact. -/
theorem grid_trace_strict_bend (op : IsOpen Ω) (cv : ConvexOn ℝ Ω g) (flat : doubleRulingFlats N g)
    {s t r : ℝ} (hr : 0<r) (mid : gridPoint s t ∈ N) (base : gridPoint s t ∈ Ω)
    (left : gridPoint s (t-r) ∈ Ω) (right : gridPoint s (t+r) ∈ Ω) :
    2*g (gridPoint s t) < g (gridPoint s (t-r))+g (gridPoint s (t+r)) := by
  obtain ⟨p,hp⟩ := subgradOn_nonempty op cv base
  have one := hp _ left
  have two := hp _ right
  have neg : gridPoint s (t-r)-gridPoint s t = (-r) • probe s := by simpa [sub_eq_add_neg] using transverse_change s t (-r)
  rw [neg,map_smul,smul_eq_mul] at one
  rw [transverse_change,map_smul,smul_eq_mul] at two
  by_contra! fail
  have contact {a : ℝ} (ha : gridPoint s a ∈ Ω) (eq : g (gridPoint s a) = g (gridPoint s t)+p (gridPoint s a-gridPoint s t)) :
      gridPoint s a ∈ contactSet Ω g p := by
    refine ⟨ha,fun z hz => ?_⟩
    have h := hp z hz
    rw [eq,map_sub,map_sub]
    rw [map_sub] at h
    linarith
  have l := contact left (by rw [neg,map_smul,smul_eq_mul]; linarith)
  have h := contact right (by rw [transverse_change,map_smul,smul_eq_mul]; linarith)
  have half : chord (1/2) (gridPoint s (t-r)) (gridPoint s (t+r))=gridPoint s t := by
    ext j
    fin_cases j <;> simp [chord,gridPoint,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;> ring
  have bad := second_eq_at_graph_contact cv flat l h (s := (1/2:ℝ)) (by constructor <;> norm_num)
    (half ▸ mid) (by rw [half]; simp [height,gridPoint])
  simp only [gridPoint,xyz_second] at bad
  linarith

/-- The one-dimensional bend estimate holds at every small scale for the
restriction of the original double potential, requiring convexity only on
its chart domain. -/
theorem exists_controlled_grid_bend (op : IsOpen Ω) (cv : ConvexOn ℝ Ω g) (flat : doubleRulingFlats N g)
    {s a : ℝ} (ha : 0<a) (mid : gridPoint s 0 ∈ N)
    (inc : ∀ t ∈ Icc (-4*a) (4*a), gridPoint s t ∈ Ω) {R : ℝ} (rad : 1≤R) :
    ∃ C : ℝ, 0<C ∧ ∀ r : ℝ, 0<r → R*r<a → ∃ t ∈ Icc (-2*a) (2*a),
      0 < lineBend (fun v => g (gridPoint s v)) r t ∧
      lineBend (fun v => g (gridPoint s v)) (R*r) t ≤ C*lineBend (fun v => g (gridPoint s v)) r t := by
  let I := Icc (-4*a) (4*a)
  let A := fun v => g (gridPoint s v)
  have map := grid_parameter_lipschitz s
  have cover : gridPoint s '' I ⊆ Ω := by rintro _ ⟨t,ht,rfl⟩; exact inc _ ht
  obtain ⟨L,lip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_Icc.image map.continuous)
    ((cv.locallyLipschitzOn op).mono cover)
  have lipA : LipschitzOnWith (L*‖probe s‖₊) A I := lip.comp map.lipschitzOnWith (fun t ht => mem_image_of_mem _ ht)
  have cvA : ConvexOn ℝ I A := by
    refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy b c hb hc sum
    have comb : b • gridPoint s x+c • gridPoint s y=gridPoint s (b*x+c*y) := by
      ext j
      fin_cases j <;> simp [gridPoint,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;> nlinarith [congrArg (fun z : ℝ => z*s) sum]
    change g (gridPoint s (b*x+c*y)) ≤ _
    rw [← comb]
    exact cv.2 (inc _ hx) (inc _ hy) hb hc sum
  have ord : -4*a≤4*a := by linarith
  let E := fun x => A (projIcc (-4*a) (4*a) ord x)
  have ce : Continuous E := (continuousOn_iff_continuous_restrict.mp lipA.continuousOn).comp continuous_projIcc
  have eq : EqOn A E I := fun x hx => by simp [E,projIcc_of_mem ord hx]
  have le : LipschitzOnWith (L*‖probe s‖₊) E I := fun x hx y hy => by rw [← eq hx,← eq hy]; exact lipA hx hy
  have origin : 0∈I := ⟨by linarith,by linarith⟩
  have minus : -a∈I := ⟨by linarith,by linarith⟩
  have plus : a∈I := ⟨by linarith,by linarith⟩
  have base : 2*E 0 < E (-a)+E a := by
    rw [← eq origin,← eq minus,← eq plus]
    simpa [A] using grid_trace_strict_bend op cv flat ha mid (inc _ origin)
      (by simpa using inc _ minus) (by simpa using inc _ plus)
  obtain ⟨C,hC,good⟩ := exists_controlled_lineBend ce ha (cvA.congr eq) le base rad
  refine ⟨C,hC,?_⟩
  intro r hr small
  obtain ⟨t,ht,hPOS,hBD⟩ := good r hr small
  have hs : r≤R*r := by simpa using mul_le_mul_of_nonneg_right rad hr.le
  have same {d : ℝ} (lo : 0≤d) (hi : d≤R*r) : lineBend A d t=lineBend E d t := by
    unfold lineBend
    rw [eq (show t+d∈I from ⟨by linarith [ht.1],by linarith [ht.2]⟩),
      eq (show t∈I from ⟨by linarith [ht.1],by linarith [ht.2]⟩),
      eq (show t-d∈I from ⟨by linarith [ht.1],by linarith [ht.2]⟩)]
  exact ⟨t,ht,(same hr.le hs).symm ▸ hPOS,by
    change lineBend A (R*r) t ≤ C*lineBend A r t
    rwa [same (hr.le.trans hs) le_rfl,same hr.le hs]⟩

end AFEquality.Parabolic
