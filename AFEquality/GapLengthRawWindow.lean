/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.GapLengthRawCrossings
import AFEquality.GapLengthRawContinuity

/-! A single choice of the odd and double entries on a ball, and the
incidence description of the extreme set there. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Module RuledQuadric

structure GapRulingWindow {Ω F a R} (S : GapNullBall Ω F a R) where
  permutation : Equiv.Perm (Fin 3)
  radius : ℝ
  positive : 0<radius
  small : radius≤R/16
  labels : ∀ x ∈ ball a radius, extremeOn Ω F x →
    gapFlatSpace Ω (F (permutation 1)) x = gapFlatSpace Ω (F (permutation 2)) x ∧
    gapFlatSpace Ω (F (permutation 0)) x ≠ gapFlatSpace Ω (F (permutation 1)) x

theorem GapNullBall.ruling_window {Ω F a R} (S : GapNullBall Ω F a R) (base : extremeOn Ω F a)
    (duplicate : ∀ x ∈ ball a (R/2), extremeOn Ω F x → ∃ j k : Fin 3, j ≠ k ∧
      gapFlatSpace Ω (F j) x=gapFlatSpace Ω (F k) x) : Nonempty (GapRulingWindow S) := by
  obtain ⟨σ,ε,pos,_,labels⟩ := fixed_pair_of_exclusion S.open_domain a S.positive S.contains F
    S.convex S.nullity base duplicate
  exact ⟨⟨σ,min ε (R/16),lt_min pos (div_pos S.positive (by norm_num)),min_le_right ..,
    fun x hx => labels x (ball_subset_ball (min_le_left ..) hx)⟩⟩

def GapRulingWindow.family {Ω F a R} {S : GapNullBall Ω F a R} (W : GapRulingWindow S) (j : Fin 3) :=
  (gapRuling Ω (F (W.permutation j))) '' (ball a W.radius ∩ {x | extremeOn Ω F x})

theorem GapRulingWindow.within_chord {Ω F a R} {S : GapNullBall Ω F a R} (W : GapRulingWindow S)
    {x y : Space 3} (hx : x ∈ ball a W.radius) (hy : y ∈ ball a W.radius) :
    dist y x < R-dist x a := by
  have xsmall : dist x a<W.radius := hx
  have ysmall : dist y a<W.radius := hy
  linarith [dist_triangle y a x,dist_comm a x,W.small,S.positive]

theorem GapRulingWindow.inside {Ω F a R} {S : GapNullBall Ω F a R} (W : GapRulingWindow S) :
    ball a W.radius ⊆ ball a R := ball_subset_ball (by linarith [W.small,S.positive])

theorem GapRulingWindow.same_kind {Ω F a R} {S : GapNullBall Ω F a R} (W : GapRulingWindow S)
    (j : Fin 3) {U V : AffineSubspace ℝ (Space 3)} (u : U ∈ W.family j) (v : V ∈ W.family j)
    {z : Space 3} (hz : z ∈ ball a W.radius) (zu : z ∈ U) (zv : z ∈ V) : U=V := by
  obtain ⟨x,⟨hx,ex⟩,rfl⟩ := u
  obtain ⟨y,⟨hy,ey⟩,rfl⟩ := v
  exact S.same_kind_at_crossing (W.inside hx) (W.inside hy) ex ey _ zu zv
    (W.within_chord hx hz) (W.within_chord hy hz)

theorem GapRulingWindow.disjoint_families {Ω F a R} {S : GapNullBall Ω F a R} (W : GapRulingWindow S) :
    Disjoint (W.family 0) (W.family 1) := by
  apply Set.disjoint_left.mpr
  rintro L ⟨x,⟨hx,ex⟩,rfl⟩ ⟨y,⟨hy,ey⟩,eq⟩
  exact S.mixed_rulings_distinct (W.inside hy) ey _ _ (W.labels x hx ex).2 (W.within_chord hy hx) eq.symm

theorem GapRulingWindow.extreme_iff_crossing {Ω F a R} {S : GapNullBall Ω F a R} (W : GapRulingWindow S)
    {z : Space 3} (hz : z ∈ ball a W.radius) :
    extremeOn Ω F z ↔ ∃ U ∈ W.family 0, ∃ V ∈ W.family 1, z ∈ U ∧ z ∈ V := by
  constructor
  · intro ex
    exact ⟨_,⟨z,⟨hz,ex⟩,rfl⟩,_,⟨z,⟨hz,ex⟩,rfl⟩,AffineSubspace.self_mem_mk' z _,AffineSubspace.self_mem_mk' z _⟩
  · rintro ⟨_,⟨x,⟨hx,ex⟩,rfl⟩,_,⟨y,⟨hy,ey⟩,rfl⟩,zx,zy⟩
    exact (S.mixed_crossing W.permutation (W.inside hx) (W.inside hy) ex ey (W.labels x hx ex).2
      (W.labels y hy ey).1 (W.within_chord hy hx) zx zy (W.within_chord hx hz) (W.within_chord hy hz)).1

end AFEquality.Parabolic
