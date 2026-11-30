/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawSlopes
import AFEquality.GapLengthRawPageStrip

/-! The projective coordinate patch of an entry ruling. Along each
individual ruling the denominator remains valid at every extreme return. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module RuledQuadric

def gapGraphExtremes (K Ω : Set (Space 3)) (F : Fin 3 → Space 3 → ℝ) (j : Fin 3) :=
  {x ∈ K | extremeOn Ω F x ∧ (gapUnit (gapFlatSpace Ω (F j) x)).val 1 ≠ 0}

def gapGraphPartner (Ω : Set (Space 3)) (f : Space 3 → ℝ) (x : Space 3) :=
  gapPartnerOfDirection x (gapUnit (gapFlatSpace Ω f x)).val

def gapGraphDirection (L : GapPartnerLine) := xyz L.axisSlope 1 L.heightSlope

theorem GapPartnerLine.point_eq (L : GapPartnerLine) (s : ℝ) :
    L.point s = L.point 0+s • gapGraphDirection L := by
  ext n
  fin_cases n <;> simp [GapPartnerLine.point,GapPartnerLine.axis,GapPartnerLine.heightAt,
    gapGraphDirection,PiLp.add_apply,PiLp.smul_apply]

theorem gapGraph_through (Ω : Set (Space 3)) (f : Space 3 → ℝ) (x : Space 3) :
    (gapGraphPartner Ω f x).point (x 1)=x := by
  ext n
  fin_cases n <;> simp [gapGraphPartner,gapPartnerOfDirection,GapPartnerLine.point,
    GapPartnerLine.axis,GapPartnerLine.heightAt]

theorem GapNullBall.graph_range {Ω F a R} (S : GapNullBall Ω F a R) {j : Fin 3} {p : Space 3}
    (hp : p ∈ ball a R) (ex : extremeOn Ω F p) (den : (gapUnit (gapFlatSpace Ω (F j) p)).val 1 ≠ 0) :
    range (gapGraphPartner Ω (F j) p).point = (gapRuling Ω (F j) p : Set (Space 3)) := by
  let T := gapFlatSpace Ω (F j) p
  let u := gapUnit T
  have rk : finrank ℝ T=1 := (S.flat_chord hp ex j).1
  have nz : u.val ≠ 0 := fun eq => by simpa [eq] using mem_sphere_zero_iff_norm.mp u.property
  have sp : ℝ ∙ u.val=T := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr
    (gapUnit_mem rk)) (by rw [rk,finrank_span_singleton nz])
  rw [gapGraphPartner,gapPartnerOfDirection_range _ _ den]
  ext w
  constructor
  · rintro ⟨t,rfl⟩
    exact AffineSubspace.mem_mk'.mpr (by simpa using T.smul_mem t (gapUnit_mem rk))
  · intro mem
    have d : w-p ∈ T := AffineSubspace.mem_mk'.mp mem
    obtain ⟨t,eq⟩ := Submodule.mem_span_singleton.mp (sp.symm ▸ d)
    exact ⟨t,by change p+t • u.val=w; rw [eq]; abel⟩

theorem GapRulingWindow.graph_patch_on_line {Ω F a R} {S : GapNullBall Ω F a R} (W : GapRulingWindow S)
    {j : Fin 3} {K : Set (Space 3)} (sub : K ⊆ ball a W.radius) {p x : Space 3}
    (hp : p ∈ gapGraphExtremes K Ω F j) (onLine : x ∈ gapRuling Ω (F j) p) (hx : x ∈ K)
    (ex : extremeOn Ω F x) : x ∈ gapGraphExtremes K Ω F j := by
  obtain ⟨_,_,along⟩ := S.flat_chord (W.inside (sub hp.1)) hp.2.1 j
  exact ⟨hx,ex,by rw [(along x onLine (W.within_chord (sub hp.1) (sub hx))).1]; exact hp.2.2⟩

theorem GapRulingWindow.closed_graph_trace {Ω F a R} {S : GapNullBall Ω F a R} (W : GapRulingWindow S)
    {j : Fin 3} {K : Set (Space 3)} (sub : K ⊆ ball a W.radius) (ck : IsClosed K)
    {z : ℝ} (hp : xyz z 0 0 ∈ gapGraphExtremes K Ω F j) (ℓ : ℝ) :
    IsClosed (Icc 0 ℓ ∩ (gapGraphPartner Ω (F j) (xyz z 0 0)).point ⁻¹' gapGraphExtremes K Ω F j) := by
  let p := xyz z 0 0
  let L := gapGraphPartner Ω (F j) p
  let d := gapGraphDirection L
  have origin : L.point 0=p := by simpa [p,L] using gapGraph_through Ω (F j) p
  have rep (s : ℝ) : L.point s=p+s • d := by rw [L.point_eq,origin]
  have cont : Continuous L.point := by
    have eq : L.point=fun s : ℝ => p+s • d := funext rep
    rw [eq]; fun_prop
  have rangeL : range L.point=(gapRuling Ω (F j) p : Set (Space 3)) :=
    S.graph_range (W.inside (sub hp.1)) hp.2.1 hp.2.2
  have onLine (s : ℝ) : L.point s ∈ gapRuling Ω (F j) p := Set.ext_iff.mp rangeL _ |>.mp (mem_range_self s)
  have axis : d ∈ gapFlatSpace Ω (F j) p := by
    have mem := AffineSubspace.mem_mk'.mp (onLine 1)
    simpa only [rep,one_smul,vsub_eq_sub,add_sub_cancel_left] using mem
  have nz : d ≠ 0 := by
    intro eq
    have h := congrArg (fun z : Space 3 => z 1) eq
    simpa [d,gapGraphDirection] using h
  let I := Icc 0 ℓ ∩ L.point ⁻¹' K
  have closed := S.closed_trace (W.inside (sub hp.1)) hp.2.1 j axis nz (isClosed_Icc.inter (ck.preimage cont))
    (fun s (hs : s ∈ I) => rep s ▸ W.within_chord (sub hp.1) (sub hs.2))
  have eq : (I ∩ {s : ℝ | extremeOn Ω F (p+s • d)}) =
      Icc 0 ℓ ∩ L.point ⁻¹' gapGraphExtremes K Ω F j := by
    ext s
    change (s ∈ I ∧ extremeOn Ω F (p+s • d)) ↔ s ∈ Icc 0 ℓ ∧ L.point s ∈ gapGraphExtremes K Ω F j
    rw [← rep]
    exact ⟨fun ⟨hs,e⟩ => ⟨hs.1,W.graph_patch_on_line sub hp (onLine s) hs.2 e⟩,
      fun ⟨hs,e⟩ => ⟨⟨hs,e.1⟩,e.2.1⟩⟩
  exact eq ▸ closed

end AFEquality.Parabolic
