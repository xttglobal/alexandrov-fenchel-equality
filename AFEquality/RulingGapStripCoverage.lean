/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapStripPolynomial
import Mathlib.Topology.Homeomorph.Lemmas

/-! Projection of a strip of lines onto a fixed rectangle. The
intermediate value theorem selects the line crossing each prescribed
horizontal point. -/

noncomputable section
namespace AFEquality.Parabolic
open Set

def lineAtFirstCoordinate (b v : Space 3) (s : ℝ) :=
  b+((s-b 0)/v 0) • v

theorem lineAtFirstCoordinate_first {b v : Space 3} (nonzero : v 0≠0) (s : ℝ) :
    lineAtFirstCoordinate b v s 0=s := by
  change b 0+((s-b 0)/v 0)*v 0=s
  rw [div_mul_cancel₀ _ nonzero]
  ring

/-- The unique point of a nonvertical line above a prescribed first coordinate. -/
theorem lineAtFirstCoordinate_eq {b v x : Space 3} (nonzero : v 0≠0)
    (line : ∃ t : ℝ, x=b+t • v) : lineAtFirstCoordinate b v (x 0)=x := by
  obtain ⟨t,rfl⟩ := line
  simp only [lineAtFirstCoordinate,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,add_sub_cancel_left,
    mul_div_cancel_right₀ _ nonzero]

def sweptStrip (N : Set (Space 3)) (I : Set ℝ) (b v : ℝ → Space 3) : Set (Space 3) :=
  {x ∈ N | ∃ t ∈ I, ∃ s : ℝ, x=b t+s • v t}

def graphWindow (X Y : Set ℝ) (H : ℝ) : Set (Space 3) :=
  {x | x 0 ∈ X ∧ x 1 ∈ Y ∧ |height x| ≤ H}

/-- Projecting the compact zero set onto the rectangle gives a continuous
height when the vertical quadratic has a unique small root at each point. -/
theorem continuous_strip_height {K : Set (ℝ×ℝ)} (compact : IsCompact K) (c : Fin 10 → ℝ)
    {H m : ℝ} (hH : 0<H) (mp : 0<m)
    (tilt : ∀ z ∈ K, m ≤ verticalCoefficient c z.1 z.2-2*|c 9| * H)
    (small : ∀ z ∈ K, |affineQuadratic c (gridPoint z.1 z.2)| < m*H) :
    ∃ η : C(K,ℝ), ∀ z : K, η z ∈ Ioo (-H) H ∧ |η z| ≤ |affineQuadratic c (gridPoint z.val.1 z.val.2)|/m ∧
      ∀ θ ∈ Icc (-H) H, affineQuadratic c (xyz z.val.1 z.val.2 (z.val.1*z.val.2+θ))=0 ↔ θ=η z := by
  let I := Icc (-H) H
  let test (u : K × I) := affineQuadratic c (xyz u.1.val.1 u.1.val.2 (u.1.val.1*u.1.val.2+u.2.val))
  let G := {u : K × I | test u=0}
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have ct : Continuous test := by simp [test,affineQuadratic]; fun_prop
  letI : CompactSpace G := isCompact_iff_compactSpace.mp (isClosed_eq ct continuous_const).isCompact
  have roots (z : K) := unique_small_vertical_root hH mp (tilt _ z.property) (small _ z.property)
  let proj : G → K := fun w => w.val.1
  have bij : Function.Bijective proj := by
    constructor
    · intro a b eq
      obtain ⟨v,hv,zero,_,alone⟩ := roots (proj a)
      have forces (w : G) (base : proj w=proj a) : w.val.2.val=v := by
        apply alone _ w.val.2.property
        change affineQuadratic c (gridPoint (proj a).val.1 (proj a).val.2) + _ + _ = 0
        rw [← base,← vertical_quadratic_expansion]
        exact w.property
      apply Subtype.ext
      exact Prod.ext eq (Subtype.ext ((forces a rfl).trans (forces b eq.symm).symm))
    · intro z
      obtain ⟨v,hv,zero,_,_⟩ := roots z
      let θ : I := ⟨v,hv.1.le,hv.2.le⟩
      have member : (z,θ) ∈ G := by
        change affineQuadratic c (xyz z.val.1 z.val.2 (z.val.1*z.val.2+v))=0
        rw [vertical_quadratic_expansion]
        exact zero
      exact ⟨⟨(z,θ),member⟩,rfl⟩
  let e : G ≃ K := Equiv.ofBijective proj bij
  let homeo : G ≃ₜ K := Continuous.homeoOfEquivCompactToT2 (f:=e) (continuous_fst.comp continuous_subtype_val)
  let η : C(K,ℝ) := ⟨fun z => (homeo.symm z).val.2.val,
    continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp homeo.symm.continuous))⟩
  refine ⟨η,fun z => ?_⟩
  obtain ⟨v,hv,zero,bound,alone⟩ := roots z
  have base : (homeo.symm z).val.1=z := homeo.apply_symm_apply z
  have ηroot := (homeo.symm z).property
  change affineQuadratic c (xyz (homeo.symm z).val.1.val.1 (homeo.symm z).val.1.val.2
    ((homeo.symm z).val.1.val.1*(homeo.symm z).val.1.val.2+η z))=0 at ηroot
  rw [base,vertical_quadratic_expansion] at ηroot
  have agree := alone (η z) (homeo.symm z).val.2.property ηroot
  rw [agree]
  refine ⟨hv,bound,fun θ hθ => ?_⟩
  rw [vertical_quadratic_expansion]
  exact ⟨alone _ hθ,fun e => e ▸ zero⟩

/-- The entire strip over the rectangle is the graph of the selected
quadratic root. The edge inequalities can be strict, as they are after
the uniform chord convergence. -/
theorem strip_is_graph_on_fixed_rectangle {X : Set ℝ} {l h a b H : ℝ} (param : a ≤ b)
    {N : Set (Space 3)} {base dir : ℝ → Space 3} (baseCont : ContinuousOn base (Icc a b))
    (dirCont : ContinuousOn dir (Icc a b)) (nonvertical : ∀ t ∈ Icc a b, dir t 0≠0)
    (edges : ∀ s ∈ X, lineAtFirstCoordinate (base a) (dir a) s 1 ≤ l ∧
      h ≤ lineAtFirstCoordinate (base b) (dir b) s 1)
    (strip : ∀ s ∈ X, ∀ t ∈ Icc a b, lineAtFirstCoordinate (base t) (dir t) s 1 ∈ Icc l h →
      lineAtFirstCoordinate (base t) (dir t) s ∈ N ∧ |height (lineAtFirstCoordinate (base t) (dir t) s)| ≤ H)
    {P : Space 3 → ℝ} (equation : ∀ x ∈ sweptStrip N (Icc a b) base dir, P x=0)
    {η : ℝ×ℝ → ℝ} (unique : ∀ s ∈ X, ∀ t ∈ Icc l h, ∀ z, |z| ≤ H →
      P (xyz s t (s*t+z))=0 → z=η (s,t)) :
    ∀ x ∈ graphWindow X (Icc l h) H, x ∈ sweptStrip N (Icc a b) base dir ↔ height x=η (x 0,x 1) := by
  have recover (z : Space 3) : xyz (z 0) (z 1) (z 0*z 1+height z)=z := by
    ext i
    fin_cases i <;> simp [height] <;> ring
  intro x window
  obtain ⟨xs,xt,xh⟩ := window
  constructor
  · intro member
    exact unique _ xs _ xt _ xh ((recover x).symm ▸ equation x member)
  · intro graph
    let point := fun t => lineAtFirstCoordinate (base t) (dir t) (x 0)
    have c₁ (i : Fin 3) : ContinuousOn (fun t => base t i) (Icc a b) :=
      (PiLp.continuous_apply 2 _ i).continuousOn.comp baseCont (mapsTo_univ ..)
    have c₂ (i : Fin 3) : ContinuousOn (fun t => dir t i) (Icc a b) :=
      (PiLp.continuous_apply 2 _ i).continuousOn.comp dirCont (mapsTo_univ ..)
    have paramCont : ContinuousOn (fun t => point t 1) (Icc a b) := by
      change ContinuousOn (fun t => base t 1+((x 0-base t 0)/dir t 0)*dir t 1) _
      exact (c₁ 1).add (((continuousOn_const.sub (c₁ 0)).div (c₂ 0) nonvertical).mul (c₂ 1))
    obtain ⟨t,tin,same⟩ := intermediate_value_Icc param paramCont
      (show x 1 ∈ Icc (point a 1) (point b 1) from ⟨(edges _ xs).1.trans xt.1,xt.2.trans (edges _ xs).2⟩)
    have second : point t 1=x 1 := same
    have first : point t 0=x 0 := lineAtFirstCoordinate_first (nonvertical _ tin) _
    have control := strip _ xs t tin (second.symm ▸ xt)
    have member : point t ∈ sweptStrip N (Icc a b) base dir := ⟨control.1,t,tin,_,rfl⟩
    have pointRoot : P (xyz ((point t) 0) ((point t) 1)
        (((point t) 0)*((point t) 1)+height (point t)))=0 := (recover _).symm ▸ equation _ member
    rw [first,second] at pointRoot
    have root := unique _ xs _ xt (height (point t)) control.2 pointRoot
    have samePoint : point t = x := by
      rw [← recover (point t),first,second,root,← graph,recover]
    exact samePoint ▸ member

end AFEquality.Parabolic
