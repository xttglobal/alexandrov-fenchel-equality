/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.DoubleWallExclusion
import AFEquality.MixedWallExclusion
import AFEquality.EnvelopeBoxWitness

/-! The wall alternative disappears in every sufficiently small box.
Consequently a normalized envelope forces off-quadric extremes to approach
the marked point. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter
open scoped Topology

theorem NormalizedEnvelope.no_box_walls {Ω : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ}
    {R w b : ℝ} (E : NormalizedEnvelope Ω F R w b) :
    let f := fun j => ballEnvelope 0 b (F j)
    ∃ δ > (0:ℝ), ∀ r, 0<r → r≤δ → ∀ x ∈ parabolicBox r, ¬ BoxWallAt Ω f x := by
  intro f
  obtain ⟨η,pos,mixed⟩ := E.centered.exclude_mixed_wall E.open_domain E.domain_room
  have dbl := E.centered.exclude_double_wall E.open_domain E.domain_room
  refine ⟨min η (b/1048576),lt_min pos (div_pos E.centered.positive (by norm_num)),?_⟩
  intro r rp cap x box wall
  obtain ⟨o,N,nz,ker,rank,common,slopes⟩ := wall
  by_cases odd : o=0
  · subst o
    exact dbl r rp (cap.trans (min_le_right ..)) x box N nz ker rank common slopes
  · exact mixed r rp (cap.trans (min_le_left ..)) x box o odd N nz ker common slopes

theorem NormalizedEnvelope.accumulating_extremes {Ω : Set (Space 3)} {F : Fin 3 → Space 3 → ℝ}
    {R w b : ℝ} (E : NormalizedEnvelope Ω F R w b) :
    let G := fun j => ballEnvelope 0 b (F j)
    (0 : Space 3) ∈ closure ({x | RuledQuadric.extremeOn Ω G x} \ {x | height x=0}) := by
  intro G
  obtain ⟨δ,dp,boxes⟩ := E.off_quadric_boxes
  obtain ⟨η,hη,noWall⟩ := E.no_box_walls
  rw [mem_closure_iff_nhds]
  intro U nb
  obtain ⟨t,tp,inc⟩ := parabolicBox_subset_nhds nb
  let r := min t (min δ η)
  have rp : 0<r := lt_min tp (lt_min dp hη)
  obtain ⟨x,box,off,alt⟩ := boxes r rp ((min_le_right ..).trans (min_le_left ..))
  exact ⟨x,inc r rp (min_le_left ..) box,alt.resolve_right (noWall r rp
    ((min_le_right ..).trans (min_le_right ..)) x box),off⟩

end AFEquality.Parabolic
