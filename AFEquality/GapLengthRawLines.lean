/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawAxis

/-! Build the line data of the gap-length bound from the local chart.
The variation hypothesis is plane variation on the axial trace. The
chart data specify where its two nonzero projective denominators may be
used. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Module Extrusion RuledQuadric
open scoped Topology

def gapAxialSlope (Ω : Set (Space 3)) (f : Space 3 → ℝ) (i : Fin 3) (w : Space 3) :=
  (gapUnit (gapFlatSpace Ω f w)).val i / (gapUnit (gapFlatSpace Ω f w)).val 0

theorem GapPageAxis.lines {Ω F a R} {S : GapNullBall Ω F a R} {W : GapRulingWindow S} {j k K h}
    (P : GapPageAxis W j k K h) (N : Set (Space 3)) (op : IsOpen N) (inN : ∀ s ∈ Ioo (-h) h, gapAxis s ∈ N)
    (G : Fin 3 → Space 3 → ℝ) (cont : ∀ i, ContinuousOn (G i) N)
    (agree : ∀ i, EqOn (G i) (F i) (ball a R))
    (ext : ∀ x ∈ K, extremeOn Ω F x → x ∈ functionExtremePoints G)
    (den : ∀ p ∈ gapGraphExtremes K Ω F j ∩ N, (gapUnit (gapFlatSpace Ω (F k) p)).val 0 ≠ 0)
    (room : ∀ p ∈ gapGraphExtremes K Ω F j ∩ N, ∀ t ∈ Ioo (-h) h,
      let z := gapAxialPoint (gapAxialSlope Ω (F k) 1) (gapAxialSlope Ω (F k) 2) p t
      z ∈ K ∧ (extremeOn Ω F z → (gapUnit (gapFlatSpace Ω (F j) z)).val 1 ≠ 0))
    (start : 0 ∈ gapPageStarts (gapGraphExtremes K Ω F j) (gapGraphPartner Ω (F j)))
    (variation : ∀ s ∈ gapAxisTrace (gapGraphExtremes K Ω F j) h, ∀ δ>0,
      ∃ w ∈ ball (gapAxis s) δ, w ∈ gapRuling Ω (F k) (gapAxis s) ∧ extremeOn Ω F w ∧
        gapTangentPlane Ω F j k w ≠ gapTangentPlane Ω F j k (gapAxis s)) :
    GapLengthLines G (gapGraphExtremes K Ω F j) N (gapGraphPartner Ω (F j))
      (gapAxialSlope Ω (F k) 1) (gapAxialSlope Ω (F k) 2) h := by
  let E := gapGraphExtremes K Ω F j
  let D (p : Space 3) := (gapUnit (gapFlatSpace Ω (F k) p)).val
  let row := gapAxialPoint (gapAxialSlope Ω (F k) 1) (gapAxialSlope Ω (F k) 2)
  have rho {p : Space 3} (ep : p ∈ E) := S.flat_chord (W.inside (P.within ep.1)) ep.2.1 k
  have dir {p : Space 3} (ep : p ∈ E) : D p ∈ gapFlatSpace Ω (F k) p := gapUnit_mem (rho ep).1
  have maps {p : Space 3} (ep : p ∈ E ∩ N) (s : ℝ) : row p s ∈ gapRuling Ω (F k) p := by
    rw [show row p s=p+((s-p 0)/D p 0) • D p from gapAxialPoint_of_direction D _ (den _ ep) s]
    exact AffineSubspace.mem_mk'.mpr (by simpa using (gapFlatSpace Ω (F k) p).smul_mem ((s-p 0)/D p 0) (dir ep.1))
  have mono : E ⊆ {z | extremeOn Ω F z} := fun _ e => e.2.1
  have slopes (p : Space 3) (ep : p ∈ E) (i n : Fin 3) (l : Fin 3)
      (nz : (gapUnit (gapFlatSpace Ω (F l) p)).val n ≠ 0) :=
    (S.slope_continuity (W.inside (P.within ep.1)) ep.2.1 l
      (LinearIsometryEquiv.refl ℝ (Space 3)) i n nz).mono mono
  refine ⟨P.positive,op,cont,inN,fun s hs => ext _ hs.2.1 hs.2.2.1,P.plane_trace variation,start,?_,?_,?_,?_,?_⟩
  · intro p _
    have h := gapGraph_through Ω (F j) p
    exact ⟨by simpa [GapPartnerLine.point] using congrArg (fun z : Space 3 => z 0) h,
      by simpa [GapPartnerLine.point] using congrArg (fun z : Space 3 => z 2) h⟩
  · intro s hs
    exact ⟨slopes _ hs.2 0 1 j hs.2.2.2,slopes _ hs.2 2 1 j hs.2.2.2⟩
  · intro s hs
    let p := gapAxis s
    have nz := den p ⟨hs.2,inN s hs.1⟩
    have dp : D p ∈ gapFlatSpace Ω (F k) p := dir (p := p) hs.2
    have hit : p+D p ∈ gapRuling Ω (F k) p := AffineSubspace.mem_mk'.mpr (by simpa using dp)
    obtain ⟨t,et⟩ := (Set.ext_iff.mp (P.axis_line s hs.2.1) _).mp hit
    have e₁ := congrArg (fun w : Space 3 => w 1) et
    have e₂ := congrArg (fun w : Space 3 => w 2) et
    have v₁ : D p 1=0 := by simpa [p,gapAxis,PiLp.add_apply] using e₁.symm
    have v₂ : D p 2=0 := by simpa [p,gapAxis,PiLp.add_apply] using e₂.symm
    exact ⟨slopes _ hs.2 1 0 k nz,slopes _ hs.2 2 0 k nz,by change D p 1 / _=0; rw [v₁,zero_div],
      by change D p 2 / _=0; rw [v₂,zero_div]⟩
  · intro p ep off s hs eq
    have hit := maps ep s
    change row p s=gapAxis s at eq
    rw [eq] at hit
    have ps := P.within (P.axis_window s hs).1
    have atPoint := S.ruling_at (W.inside (P.within ep.1.1)) ep.1.2.1 k hit (W.within_chord (P.within ep.1.1) ps)
    have pon : p ∈ gapRuling Ω (F k) (gapAxis s) := atPoint.symm ▸ AffineSubspace.self_mem_mk' _ _
    obtain ⟨t,et⟩ := (Set.ext_iff.mp (P.axis_line s (P.axis_window s hs).1) _).mp pon
    exact off (by simpa [gapAxis] using congrArg (fun z : Space 3 => z 1) et.symm)
  · intro p ep t ht outside i
    let u := (D p 0)⁻¹ • D p
    let c := p-(p 0) • u
    have formula (s : ℝ) : row p s=c+s • u := by
      rw [show row p s=p+((s-p 0)/D p 0) • D p from gapAxialPoint_of_direction D _ (den _ ep) s]
      dsimp [c,u]; rw [div_eq_mul_inv]; module
    obtain ⟨inK,active⟩ := room p ep t ht
    have here : row p t ∈ ball a W.radius := P.within inK
    have no : ¬extremeOn Ω F (row p t) := fun e => outside ⟨inK,e,active e⟩
    have has := S.nonextreme_on_chord (W.inside (P.within ep.1.1)) ep.1.2.1 k (maps ep t)
      (W.within_chord (P.within ep.1.1) here) no i ((gapFlatSpace Ω (F k) p).smul_mem (D p 0)⁻¹ (dir ep.1))
    change u ∈ gapFlatSpace Ω (F i) (row p t) at has
    have inside := S.contains (ball_subset_closedBall (W.inside here))
    have germs := gap_affine_germ S.open_domain (S.convex i) c u t ((formula t) ▸ inside) ((formula t) ▸ has)
    obtain ⟨A,B,germ⟩ := germs
    have cr : Continuous (row p) := by rw [funext formula]; fun_prop
    refine ⟨A,B,?_⟩
    filter_upwards [germ,(isOpen_ball.preimage cr).mem_nhds (W.inside here)] with s hs hb
    exact ((agree i hb).trans ((congrArg (F i) (formula s)).trans hs))

end AFEquality.Parabolic
