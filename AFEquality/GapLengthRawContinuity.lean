/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawChords

/-! Continuity of each unoriented ruling direction on the original
extreme set, including continuity of the slopes in every nonsingular
coordinate chart of the projective plane. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Module Extrusion RuledQuadric
open scoped Topology

theorem GapNullBall.direction_continuity {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x ∈ ball a R) (ex : extremeOn Ω F x) (j : Fin 3) {O : Set (Sphere 3)} (op : IsOpen O)
    (base : ∀ u : Sphere 3, u.val ∈ gapFlatSpace Ω (F j) x → u ∈ O) :
    ∀ᶠ z in 𝓝 x, extremeOn Ω F z → ∀ u : Sphere 3, u.val ∈ gapFlatSpace Ω (F j) z → u ∈ O := by
  let ε := (R-dist x a)/4
  have px : dist x a<R := hx
  have pos : 0<ε := by dsimp [ε]; linarith
  let E := {z | extremeOn Ω F z} ∩ ball x ε
  obtain ⟨C,_,rep⟩ := exists_body_chart_eqOn (0 : Fin 4) S.open_domain (isCompact_closedBall a R)
    S.contains (S.convex j) ⟨a,mem_closedBall_self S.positive.le⟩
  let f := chartFunction (0 : Fin 4) C
  have agree (y : Space 3) (hy : y ∈ ball a R) : f y=F j y := rep (ball_subset_closedBall hy)
  have chord (z) (hz : z ∈ E) (u : Sphere 3) :
      u.val ∈ gapFlatSpace Ω (F j) z ↔ midpointFlat f z u ε := by
    have zx : dist z x<ε := hz.2
    have room : dist z a + ε < R := by
      dsimp [ε] at zx ⊢
      linarith [dist_triangle z x a]
    have zb : z ∈ ball a R := show dist z a<R by linarith
    let v := ε • u.val
    have nv : ‖v‖=ε := by simp [v,norm_smul,abs_of_pos pos,mem_sphere_zero_iff_norm.mp u.property]
    have dp : dist (z+v) z=ε := by simpa [dist_eq_norm] using nv
    have dm : dist (z-v) z=ε := by simpa [dist_eq_norm] using nv
    have bp : z+v ∈ ball a R := (dist_triangle _ z a).trans_lt (by linarith)
    have bm : z-v ∈ ball a R := (dist_triangle _ z a).trans_lt (by linarith)
    change _ ↔ f (z+v)+f (z-v)=2*f z
    rw [agree _ bp,agree _ bm,agree _ zb]
    constructor
    · intro hu
      obtain ⟨_,p,along⟩ := S.flat_chord zb hz.1 j
      have mem : v ∈ gapFlatSpace Ω (F j) z := (gapFlatSpace Ω (F j) z).smul_mem ε hu
      have pl : z+v ∈ gapRuling Ω (F j) z := AffineSubspace.mem_mk'.mpr (by simpa using mem)
      have mi : z-v ∈ gapRuling Ω (F j) z := AffineSubspace.mem_mk'.mpr (by
        simpa using (gapFlatSpace Ω (F j) z).neg_mem mem)
      have eq₁ := (along _ pl (by linarith)).2.1
      have eq₂ := (along _ mi (by linarith)).2.1
      simp only [add_sub_cancel_left,sub_sub_cancel_left,map_neg] at eq₁ eq₂
      linarith
    · intro h
      exact Submodule.subset_span ⟨ε,pos,S.contains (ball_subset_closedBall bp),
        S.contains (ball_subset_closedBall bm),h⟩
  have ev := unit_flats_eventually_mem (E := E) (a := x) ⟨ex,mem_ball_self pos⟩
    (continuousOn_univ.mp ((convexOn_chartFunction (0 : Fin 4) C).continuousOn isOpen_univ))
    (fun z => gapFlatSpace Ω (F j) z) chord op base
  filter_upwards [ev,ball_mem_nhds x pos] with z hz hb ez
  exact hz ⟨ez,hb⟩

end AFEquality.Parabolic
