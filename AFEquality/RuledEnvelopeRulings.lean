/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledEnvelopeFlats
import AFEquality.RulingGapExclusion

/-! Affinity and strict exclusion on the two rulings of the preserved piece. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter
open scoped Topology

/-- Parameterization of entry i's prescribed ruling at fixed coordinate c. -/
def gridRulingPoint (i : Fin 3) (c t : ℝ) : Space 3 :=
  if i=0 then gridPoint c t else gridPoint t c

private def gridRulingTangent (i : Fin 3) (c : ℝ) : Space 3 :=
  if i=0 then xyz 0 1 c else xyz 1 0 c

private theorem gridRulingPoint_shift (i : Fin 3) (c t s : ℝ) :
    gridRulingPoint i c t+(s-t) • gridRulingTangent i c=gridRulingPoint i c s := by
  by_cases h : i=0 <;> ext j <;> fin_cases j <;>
    simp [gridRulingPoint,gridRulingTangent,gridPoint,h,PiLp.add_apply,PiLp.smul_apply] <;> ring

/-- Ruling directions on a ruled piece are flat. The whole connected trace
has a single slope and intercept, including when the interval includes either
endpoint. -/
theorem RuledPiece.affine_on_grid_ruling {Ω P : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ}
    (piece : RuledPiece Ω P F) (ho : IsOpen Ω) (hf : ∀ i, ConvexOn ℝ Ω (F i))
    (i : Fin 3) (c : ℝ) {T : Set ℝ} (pre : IsPreconnected T)
    (trace : ∀ t ∈ T, gridRulingPoint i c t ∈ P) :
    ∃ a b : ℝ, ∀ t ∈ T, F i (gridRulingPoint i c t)=a*t+b := by
  apply affine_on_preconnected_of_local pre
  intro t ht
  let x := gridRulingPoint i c t
  let d := gridRulingTangent i c
  have mem := trace t ht
  have dir : d ∈ flatDirectionsOn Ω (F i) x := (piece.ruling i x mem d).mpr (by
    by_cases h : i=0 <;> simp [d,x,graphRulingDirection,gridRulingTangent,gridRulingPoint,gridPoint,h])
  obtain ⟨p,hp⟩ := subgradOn_nonempty ho (hf i) (piece.inside mem)
  rw [flatDirectionsOn_eq_lineGerms (hf i) (piece.inside mem) hp] at dir
  change ∀ᶠ s : ℝ in 𝓝 0, x+s • d ∈ contactSet Ω (F i) p at dir
  have shift : Tendsto (fun s : ℝ => s-t) (𝓝 t) (𝓝 0) := by
    simpa only [sub_self] using (show Continuous (fun s : ℝ => s-t) by fun_prop).tendsto t
  refine ⟨p d,F i x-t*p d,?_⟩
  filter_upwards [shift dir] with s cs
  have eq := contact_intercept cs (show x ∈ contactSet Ω (F i) p from ⟨piece.inside mem,hp⟩)
  have path : x+(s-t) • d=gridRulingPoint i c s := gridRulingPoint_shift i c t s
  change F i (x+(s-t) • d)-p (x+(s-t) • d)=F i x-p x at eq
  simp only [map_add,map_smul,smul_eq_mul] at eq
  rw [path] at eq
  change F i (gridRulingPoint i c s)=_
  linarith

/-- Transverse directions on a ruled piece are not flat. Even the endpoints
and midpoint of a nondegenerate transverse segment on the chart cannot satisfy
Jensen equality if its midpoint lies on the piece. -/
theorem RuledPiece.strict_on_opposite_ruling {Ω P : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ}
    (piece : RuledPiece Ω P F) (hf : ∀ i, ConvexOn ℝ Ω (F i))
    {i j : Fin 3} (opp : (i=0 ∧ j≠0) ∨ (i≠0 ∧ j=0)) (c t : ℝ) {s : ℝ} (hs : 0 < s)
    (mid : gridRulingPoint j c t ∈ P) (left : gridRulingPoint j c (t-s) ∈ Ω)
    (right : gridRulingPoint j c (t+s) ∈ Ω) :
    2*F i (gridRulingPoint j c t) < F i (gridRulingPoint j c (t-s))+F i (gridRulingPoint j c (t+s)) := by
  let x := gridRulingPoint j c t
  let d := gridRulingTangent j c
  have p : x+s • d = gridRulingPoint j c (t+s) := by simpa using gridRulingPoint_shift j c t (t+s)
  have m : x-s • d = gridRulingPoint j c (t-s) := by
    simpa [sub_eq_add_neg] using gridRulingPoint_shift j c t (t-s)
  have neq : d ∉ flatDirectionsOn Ω (F i) x := by
    intro h
    have rule := (piece.ruling i x mid d).mp h
    rcases opp with ⟨hi,hj⟩|⟨hi,hj⟩ <;> simp [d,gridRulingTangent,graphRulingDirection,hi,hj] at rule
  have a : x-s • d ∈ Ω := m.symm ▸ left
  have b : x+s • d ∈ Ω := p.symm ▸ right
  have lower := (hf i).2 a b (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)
  rw [show (1/2:ℝ) • (x-s • d)+(1/2:ℝ) • (x+s • d)=x by module] at lower
  simp only [smul_eq_mul] at lower
  change 2*F i x < _
  rw [← m,← p]
  by_contra! bad
  exact neq ⟨s,hs,b,a,by linarith⟩

end AFEquality.Parabolic
