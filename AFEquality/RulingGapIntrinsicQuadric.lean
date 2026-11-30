/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapIntrinsicSquare
import AFEquality.RulingGapNormalizedExclusion

/-! Integration of the unnormalized ruling grid with the projective
extraction and the positive-sheet contradiction. Only double *germs*
on the full transverse stroke need a common split quadric. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter RuledQuadric
open scoped Topology ENNReal

def ExtremeRulingGrid.quadricSubstrip {Ω G r δ y} (grid : ExtremeRulingGrid Ω G r δ y) : Prop :=
  ∃ J : Set ℝ, ∃ M : Transformation, (interior J).Nonempty ∧ J⊆Icc (-δ) δ ∧
    ∀ s∈interior J, ∀ t∈Ioo (-δ) δ, ∀ᶠ u : ℝ in 𝓝 0,
      splitForm (M ((((y+s • grid.base.val)+t • (grid.odd s).val)+u • (grid.double s t).val),1))=0

def ExtremeRulingGrid.restrict {Ω G r δ y} (grid : ExtremeRulingGrid Ω G r δ y) {d : ℝ} (le : d≤δ) :
    ExtremeRulingGrid Ω G r d y := by
  have inc : Icc (-d) d⊆Icc (-δ) δ := Icc_subset_Icc (neg_le_neg le) le
  exact ⟨grid.base,grid.odd,grid.double,grid.base_mem,fun s si => grid.odd_mem s (inc si),
    grid.odd_continuous.mono inc,fun s si t ti => grid.extreme s (inc si) t (inc ti),
    fun s si t ti => grid.double_mem s (inc si) t (inc ti),
    fun s si => (grid.double_continuous s (inc si)).mono inc,
    fun s si t ti => grid.transverse s (inc si) t (inc ti)⟩

/-- The selected quadric contains the entire odd stem line by its
germ at parameter zero, obtained by specializing each double germ
above that stem. The whole chords and ranks are supplied by nullity. -/
theorem ExtremeRulingGrid.incidence_of_quadric {Ω G R r δ y} (grid : ExtremeRulingGrid Ω G r δ y)
    (S : GapNullBall Ω G 0 R) (room : 3*r≤R) (positive : 0<δ)
    (yi : y∈ball (0 : Space 3) r) (ye : extremeOn Ω G y) (quadric : grid.quadricSubstrip) :
    Nonempty (OffPieceIncidenceSquare r δ {z | extremeOn Ω G z} (G 0) (G 1) y) := by
  obtain ⟨J,M,some,sub,germ⟩ := quadric
  have sj s (h : s∈interior J) : s∈Icc (-δ) δ := sub (interior_subset h)
  refine ⟨S.offPieceIncidenceSquare room positive yi ye grid.base grid.base_mem grid.odd grid.double J some sub M
    (fun s hs t ht => grid.extreme s (sj s hs) t (Ioo_subset_Icc_self ht))
    (fun s hs => grid.odd_mem s (sj s hs))
    (fun s hs t ht => grid.double_mem s (sj s hs) t (Ioo_subset_Icc_self ht))
    (fun s hs => (grid.double_continuous s (sj s hs)).mono Ioo_subset_Icc_self)
    (fun s hs t ht => grid.transverse s (sj s hs) t (Ioo_subset_Icc_self ht)) ?_ germ⟩
  intro s hs
  filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ)∈Ioo (-δ) δ from ⟨neg_lt_zero.mpr positive,positive⟩)] with t ti
  simpa using (germ s hs t ti).self_of_nhds

/-- The local projective step of the quadric patch construction. Every
sufficiently small extreme square carries a strip of double germs on one
split quadric, on its *prescribed* transverse interval. -/
def localQuadricSubstrips (Ω : Set (Space 3)) (G : Fin 3 → Space 3 → ℝ) (r : ℝ) (b : Space 3) : Prop :=
  ∃ ε : ℝ, 0<ε ∧ ∀ y∈ball b ε, extremeOn Ω G y → height y≠0 → ∀ δ∈Ioo 0 ε,
    ∀ grid : ExtremeRulingGrid Ω G r δ y, grid.quadricSubstrip

theorem NormalizedEnvelope.incidence_of_local_quadric_substrips {Ω F R w r} (env : NormalizedEnvelope Ω F R w r)
    {b : Space 3} (bi : b∈ball (0 : Space 3) r) (level : height b=0)
    (gap : localRulingGapBound Ω (fun j => ballEnvelope 0 r (F j)) b)
    (quadric : localQuadricSubstrips Ω (fun j => ballEnvelope 0 r (F j)) r b) :
    let G := fun j => ballEnvelope 0 r (F j)
    localIncidenceSquares r {z | extremeOn Ω G z} (G 0) (G 1) b := by
  obtain ⟨a,ap,room,build⟩ := env.uniform_extreme_ruling_grids bi level gap
  obtain ⟨ε,ep,extract⟩ := quadric
  let δ := min a (ε/2)
  have dp : 0<δ := lt_min ap (half_pos ep)
  have da : δ≤a := min_le_left _ _
  have de : δ<ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self ep)
  have fits : closedBall b δ⊆ball 0 r := (closedBall_subset_closedBall da).trans room
  refine ⟨δ,ball b δ,dp,isOpen_ball,mem_ball_self dp,ball_subset_closedBall.trans fits,fits,?_⟩
  intro y hy off
  let grid := ((build y ((ball_subset_ball da) hy.2) hy.1).some).restrict da
  exact grid.incidence_of_quadric env.gap_null_ball env.centered.clearance.le dp
    (fits (ball_subset_closedBall hy.2)) hy.1 (extract y ((ball_subset_ball de.le) hy.2) hy.1 off δ ⟨dp,de⟩ grid)

/-- The fixed neighborhood with no off-quadric extremes, from
the original gap lower bound and the local projective substrip theorem. -/
theorem NormalizedEnvelope.extreme_neighborhood_of_gap_and_quadric {Ω F R w r} (env : NormalizedEnvelope Ω F R w r)
    {b : Space 3} (bi : b∈ball (0 : Space 3) r) (level : height b=0)
    (gap : localRulingGapBound Ω (fun j => ballEnvelope 0 r (F j)) b)
    (quadric : localQuadricSubstrips Ω (fun j => ballEnvelope 0 r (F j)) r b) :
    ∃ ρ : ℝ, 0<ρ ∧ ∀ z∈ball b ρ, extremeOn Ω (fun j => ballEnvelope 0 r (F j)) z → height z=0 :=
  env.neighborhood_of_incidence level (env.incidence_of_local_quadric_substrips bi level gap quadric)

/-- Distance to the off-piece extreme set is strictly positive along a
compact marked set. The lower bounds and the extracted intervals may
vary independently at each point of the compact set. -/
theorem NormalizedEnvelope.compact_distance_of_gap_and_quadric {Ω F R w r} (env : NormalizedEnvelope Ω F R w r)
    {K : Set (Space 3)} (compact : IsCompact K) (piece : ∀ b∈K, b∈ball (0 : Space 3) r ∧ height b=0)
    (gap : ∀ b∈K, localRulingGapBound Ω (fun j => ballEnvelope 0 r (F j)) b)
    (quadric : ∀ b∈K, localQuadricSubstrips Ω (fun j => ballEnvelope 0 r (F j)) r b) :
    let E := {z | extremeOn Ω (fun j => ballEnvelope 0 r (F j)) z}
    let Q := {z | height z=0}
    0<offPieceDistance K E Q ∧ ∀ z∈E, infEDist z K<offPieceDistance K E Q → height z=0 :=
  env.compact_extreme_distance compact (fun b bk => (piece b bk).2)
    (fun b bk => env.incidence_of_local_quadric_substrips (piece b bk).1 (piece b bk).2 (gap b bk) (quadric b bk))

end AFEquality.Parabolic
