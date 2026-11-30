/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.SeparatedSlotMass
import AFEquality.ParabolicTilt

/-! Local positivity from a transverse line bend. The neighborhood
and the common family of supporting tilts are constructed by continuity. -/

noncomputable section
namespace AFEquality.Extrusion.MixedChartWindow
open Set Metric Filter MeasureTheory Parabolic
open scoped Topology

variable (W : MixedChartWindow 3) (i : Fin 4)

/-- A strict middle-coordinate bend on an interior segment forces positive
mixed mass with two strictly bent one-coordinate potentials in every open
neighborhood of that segment. -/
theorem mass_pos_of_transverse_bend (U V : ℝ → ℝ) (G : W.Entry)
    (cu : ConvexOn ℝ W.domain (fun x => U (x 0))) (cv : ConvexOn ℝ W.domain (fun x => V (x 2)))
    {D : Set (Space 3)} (op : IsOpen D) (di : D⊆interior W.region) {s y z b R : ℝ} (bp : 0<b) (rp : 0<R)
    (segment : ∀ t∈Icc (y-b) (y+b), xyz s t z ∈ D)
    (bu : ∀ d ∈ Ioo 0 R, 2*U s < U (s-d)+U (s+d)) (bv : ∀ d ∈ Ioo 0 R, 2*V z<V (z-d)+V (z+d))
    (bend : 2*G.val (xyz s y z) < G.val (xyz s (y-b) z)+G.val (xyz s (y+b) z)) :
    0 < (W.mass i ![⟨_,cu⟩,⟨_,cv⟩,G]).real D := by
  let J := Icc (y-b) (y+b)
  let p : ℝ×ℝ := (s,z)
  let make (v : (ℝ×ℝ)×ℝ) := xyz v.1.1 v.2 v.1.2
  have cm : Continuous make := by unfold make xyz; fun_prop
  obtain ⟨O,P,openO,_,atP,cover,tube⟩ := generalized_tube_lemma (isCompact_singleton (x:=p))
    (isCompact_Icc (a:=y-b) (b:=y+b)) (op.preimage cm)
    (show {p} ×ˢ J ⊆ make ⁻¹' D by
      rintro ⟨v,t⟩ ⟨hv,ht⟩
      obtain rfl := mem_singleton_iff.mp hv
      exact segment t ht)
  obtain ⟨l,h,d,lh,dp,margin⟩ := strict_bend_tilt_interval (A := fun t => G.val (xyz s t z)) bp bend
  have eL := (margin l ⟨le_rfl,lh.le⟩).1
  have eR := (margin h ⟨lh.le,le_rfl⟩).2
  let F (t : ℝ) (v : ℝ×ℝ) := G.val (make (v,t))
  have cF (t) (ht : t∈J) : ContinuousAt (F t) p := by
    have inΩ := W.subset (interior_subset (di (segment t ht)))
    have cp : ContinuousAt (fun v : ℝ×ℝ => make (v,t)) p := (cm.comp (continuous_id.prodMk continuous_const)).continuousAt
    have cg : ContinuousAt G.val (make (p,t)) := (G.property.continuousOn W.isOpen).continuousAt (W.isOpen.mem_nhds inΩ)
    exact cg.comp (f:=fun v : ℝ×ℝ => make (v,t)) cp
  have yy : y∈J := ⟨by linarith,by linarith⟩
  have le : ∀ᶠ v in 𝓝 p, F y v+(-b)*l < F (y-b) v :=
    ((cF y yy).add continuousAt_const).eventually_lt (cF _ ⟨le_rfl,by linarith⟩) (by change G.val (xyz s y z)+(-b)*l<G.val (xyz s (y-b) z); linarith only [dp,eL])
  have ri : ∀ᶠ v in 𝓝 p, F y v+b*h < F (y+b) v :=
    ((cF y yy).add continuousAt_const).eventually_lt (cF _ ⟨by linarith,le_rfl⟩) (by change G.val (xyz s y z)+b*h<G.val (xyz s (y+b) z); linarith only [dp,eR])
  obtain ⟨ε,ep,near⟩ := Metric.mem_nhds_iff.mp (inter_mem (openO.mem_nhds (atP (mem_singleton p))) (le.and ri))
  let a := min (ε/2) (R/2)
  have ap : 0<a := lt_min (half_pos ep) (half_pos rp)
  have ae : a<ε := (min_le_left ..).trans_lt (by linarith)
  have ar : a<R := (min_le_right ..).trans_lt (by linarith)
  let Z : Fin 3 → ℝ := ![s,y,z]
  let rad : Fin 3 → ℝ := ![a,b,a]
  have side {x : Space 3} (hx : x∈centeredBox Z rad) : (x 0,x 2)∈ball p ε := by
    have x₀ := mem_centeredBox.mp hx 0
    have x₂ := mem_centeredBox.mp hx 2
    change s-a ≤ x 0 ∧ x 0 ≤ s+a at x₀
    change z-a ≤ x 2 ∧ x 2 ≤ z+a at x₂
    rw [mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff,abs_lt,abs_lt]
    change (-ε<x 0-s ∧ x 0-s<ε) ∧ -ε<x 2-z ∧ x 2-z<ε
    constructor <;> constructor <;> linarith [x₀.1,x₀.2,x₂.1,x₂.2]
  have self (x : Space 3) : make ((x 0,x 2),x 1)=x := by ext j; fin_cases j <;> simp [make]
  have inBox : centeredBox Z rad⊆D := by
    intro x hx
    rw [← self x]
    apply tube (show ((x 0,x 2),x 1)∈O×ˢP from ⟨(near (side hx)).1,cover (mem_centeredBox.mp hx 1)⟩)
  apply W.mass_pos_of_rectangular_bends i U V G cu cv op di (z:=Z) (r:=rad)
    (fun j => by fin_cases j <;> first | exact ap | exact bp) inBox (bu a ⟨ap,ar⟩) (bv a ⟨ap,ar⟩) lh
  intro q hq x hx face
  let v := (x 0,x 2)
  have reset : boxReset Z 1 x = make (v,y) := by
    ext j
    fin_cases j <;> simp [boxReset,Z,make,v,PiLp.sub_apply,PiLp.smul_apply]
  have vals := (near (side hx)).2
  have val : G.val x=F (x 1) v := congrArg G.val (self x).symm
  rw [reset,val]
  change F y v+(x 1-y)*q<F (x 1) v
  rcases face with lo|hi
  · change x 1=y-b at lo
    rw [lo]
    have l' : F y v+(-b)*l<F (y-b) v := vals.1
    nlinarith only [l',mul_le_mul_of_nonneg_left hq.1 bp.le]
  · change x 1=y+b at hi
    rw [hi]
    have r' : F y v+b*h<F (y+b) v := vals.2
    nlinarith only [r',mul_le_mul_of_nonneg_left hq.2 bp.le]

end AFEquality.Extrusion.MixedChartWindow
