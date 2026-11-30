/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallFullChords
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.LocallyFinite
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-! The chord and half-disc geometry in coordinates on the
wall plane. The flat may extend beyond the disc. Only its closed-disc cut
needs to be closed. Normals point out of the flat. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter
open scoped Topology RealInnerProductSpace

/-- The geometric hypotheses on a single flat after normalizing the disc. -/
structure CircleGeneratedFlat (S : Set (Space 2)) : Prop where
  convex : Convex ℝ S
  closedCut : IsClosed (S ∩ closedBall 0 1)
  generated : S ∩ ball 0 1 ⊆ convexHull ℝ (S ∩ sphere 0 1)

/-- The open-disc generation hypothesis gives the equality on the closed disc. -/
theorem CircleGeneratedFlat.cut_eq_hull {S} (flat : CircleGeneratedFlat S) :
    S ∩ closedBall 0 1 = convexHull ℝ (S ∩ sphere 0 1) := by
  refine Subset.antisymm ?_ (convexHull_min (inter_subset_inter_right _ sphere_subset_closedBall)
    (flat.convex.inter (convex_closedBall ..)))
  intro z hz
  rcases (mem_closedBall_zero_iff.mp hz.2).lt_or_eq with inside | circle
  · exact flat.generated ⟨hz.1, mem_ball_zero_iff.mpr inside⟩
  · exact subset_convexHull ℝ _ ⟨hz.1, mem_sphere_zero_iff_norm.mpr circle⟩

/-- A whole supporting chord through an interior point of the disc, with
the side occupied by the original flat in a neighborhood of that point. -/
structure LocalChord (S : Set (Space 2)) (y n : Space 2) : Prop where
  inside : ‖y‖ < 1
  unit : ‖n‖ = 1
  bound : ∀ z ∈ S, ⟪n,z⟫ ≤ ⟪n,y⟫
  section_mem : ∀ z : Space 2, ‖z‖ ≤ 1 → ⟪n,z⟫ = ⟪n,y⟫ → z ∈ S
  halfDisk : S =ᶠ[𝓝 y] {z | ⟪n,z⟫ ≤ ⟪n,y⟫}

private theorem interior_chord_halfspace {n : Space 2} (unit : ‖n‖ = 1) (a : ℝ) :
    interior {z : Space 2 | ⟪n,z⟫ ≤ a} = {z | ⟪n,z⟫ < a} := by
  let N := innerSL ℝ n
  have surj : Function.Surjective N := fun t => ⟨t • n, by
    change ⟪n,t • n⟫ = t
    rw [real_inner_smul_right, inner_self_eq_one_of_norm_eq_one unit, mul_one]⟩
  change interior (N ⁻¹' Iic a) = N ⁻¹' Iio a
  rw [N.interior_preimage surj, interior_Iic]

private theorem strict_on_interior {S : Set (Space 2)} {n : Space 2} {a : ℝ}
    (unit : ‖n‖ = 1) (bound : ∀ z ∈ S, ⟪n,z⟫ ≤ a) {p} (hp : p ∈ interior S) :
    ⟪n,p⟫ < a := by
  have sub : S ⊆ {z | ⟪n,z⟫ ≤ a} := fun z hz => bound z hz
  have h := interior_mono sub hp
  rwa [interior_chord_halfspace unit] at h

private theorem support_from_cut {S : Set (Space 2)} (cv : Convex ℝ S) {y n : Space 2}
    (hy : y ∈ S) (inside : ‖y‖ < 1)
    (bound : ∀ z ∈ S ∩ closedBall 0 1, ⟪n,z⟫ ≤ ⟪n,y⟫) :
    ∀ z ∈ S, ⟪n,z⟫ ≤ ⟪n,y⟫ := by
  let N := innerSL ℝ n
  have localMax : IsLocalMaxOn N S y := by
    have near : ball 0 1 ∈ 𝓝[S] y :=
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr inside))
    filter_upwards [self_mem_nhdsWithin,near] with z hz small
    exact bound z ⟨hz,ball_subset_closedBall small⟩
  exact fun z hz => IsMaxOn.of_isLocalMaxOn_of_concaveOn hy localMax
    (N.toLinearMap.concaveOn cv) hz

/-- Convexity fills a half-disc. Project a nearby point from an interior
point of the flat onto the supporting line. This projection is continuous
at the chord point, so its foot still belongs to the full chord. -/
private theorem halfDisk_of_section {S : Set (Space 2)} (cv : Convex ℝ S)
    (full : (interior S).Nonempty) {y n : Space 2} (inside : ‖y‖ < 1)
    (unit : ‖n‖ = 1) (bound : ∀ z ∈ S, ⟪n,z⟫ ≤ ⟪n,y⟫)
    (section_mem : ∀ z : Space 2, ‖z‖ ≤ 1 → ⟪n,z⟫ = ⟪n,y⟫ → z ∈ S) :
    S =ᶠ[𝓝 y] {z | ⟪n,z⟫ ≤ ⟪n,y⟫} := by
  obtain ⟨p,hp⟩ := full
  let N := innerSL ℝ n
  have gap : 0 < N y - N p := sub_pos.mpr (strict_on_interior unit bound hp)
  let t (z : Space 2) := (N y - N z) / (N y - N p)
  let foot (z : Space 2) := (1 - t z)⁻¹ • (z - t z • p)
  have zero : t y = 0 := by simp [t]
  have atY : foot y = y := by simp [foot,zero]
  have ct : Continuous t := (continuous_const.sub N.continuous).div_const _
  have cf : ContinuousAt foot y :=
    ((continuousAt_const.sub ct.continuousAt).inv₀ (by simp [zero])).smul
      (continuousAt_id.sub (ct.continuousAt.smul continuousAt_const))
  have footIn := cf (isOpen_ball.mem_nhds (show foot y ∈ ball 0 1 by
    rw [atY]; exact mem_ball_zero_iff.mpr inside))
  filter_upwards [footIn, ct.continuousAt (gt_mem_nhds (show t y < 1 by simp [zero]))] with z hz ht
  apply propext
  refine ⟨bound z, fun side => ?_⟩
  change N z ≤ N y at side
  have tn : 0 ≤ t z := div_nonneg (sub_nonneg.mpr side) gap.le
  have den : 1 - t z ≠ 0 := (sub_pos.mpr ht).ne'
  have ident : t z * (N y - N p) = N y - N z := div_mul_cancel₀ _ gap.ne'
  have line : N (foot z) = N y := by
    change ⟪n,(1-t z)⁻¹ • (z-t z • p)⟫ = N y
    rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right]
    change (1-t z)⁻¹ * (N z-t z * N p) = N y
    field_simp [den]
    linarith only [ident]
  have mem := cv (section_mem (foot z) (mem_ball_zero_iff.mp hz).le line)
    (interior_subset hp) (sub_pos.mpr ht).le tn (sub_add_cancel _ _)
  change z ∈ S
  simpa only [foot, smul_smul, mul_inv_cancel₀ den, one_smul, sub_add_cancel] using mem

/-- A gap arc is sufficient: if all circle contacts are on one side of
a line and its two circle intersections are contacts, the entire chord
belongs to the boundary, with the asserted local half-disc picture. -/
theorem CircleGeneratedFlat.chord_of_gap {S} (flat : CircleGeneratedFlat S)
    (full : (interior S).Nonempty) {y n : Space 2} (inside : ‖y‖ < 1) (unit : ‖n‖ = 1)
    (ends : ∀ z : Space 2, ‖z‖ = 1 → ⟪n,z⟫ = ⟪n,y⟫ → z ∈ S)
    (gap : ∀ z ∈ S ∩ sphere 0 1, ⟪n,z⟫ ≤ ⟪n,y⟫) : LocalChord S y n := by
  have line (z : Space 2) (small : ‖z‖ ≤ 1) (level : ⟪n,z⟫ = ⟪n,y⟫) :=
    closed_disk_section_mem flat.convex unit ends small level
  have cut : S ∩ closedBall 0 1 ⊆ {z | ⟪n,z⟫ ≤ ⟪n,y⟫} := by
    rw [flat.cut_eq_hull]
    exact convexHull_min (fun z hz => gap z hz) (convex_halfSpace_le (innerSL ℝ n).toLinearMap.isLinear _)
  have bound := support_from_cut flat.convex (line y inside.le rfl) inside (fun _ hz => cut hz)
  exact ⟨inside, unit, bound, line, halfDisk_of_section flat.convex full inside unit bound line⟩

/-- Every frontier point strictly inside the disc has a full supporting chord. -/
theorem CircleGeneratedFlat.chord_at_frontier {S} (flat : CircleGeneratedFlat S)
    (full : (interior (S ∩ closedBall 0 1)).Nonempty) {y : Space 2} (inside : ‖y‖ < 1)
    (boundary : y ∈ frontier S) : ∃ n, LocalChord S y n := by
  let C := S ∩ closedBall 0 1
  have compact : IsCompact C := (isCompact_closedBall _ _).of_isClosed_subset flat.closedCut inter_subset_right
  let K : Body 2 := ⟨C,flat.convex.inter (convex_closedBall ..), compact,full.mono interior_subset⟩
  have eq : C ∩ sphere 0 1 = S ∩ sphere 0 1 := by
    ext z
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,sphere_subset_closedBall h.2⟩,h.2⟩⟩
  have gen : (K : Set (Space 2)) = convexHull ℝ ((K : Set (Space 2)) ∩ sphere 0 1) := by
    change C = convexHull ℝ (C ∩ sphere 0 1)
    rw [eq]; exact flat.cut_eq_hull
  have nb : ball 0 1 ∈ 𝓝 y := isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr inside)
  have closedY : y ∈ closure C := by
    apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨z,hz,hS⟩ := (mem_closure_iff_nhds.mp boundary.1) (U ∩ ball 0 1) (inter_mem hU nb)
    exact ⟨z,hz.1,hS,ball_subset_closedBall hz.2⟩
  have bd : y ∈ frontier (K : Set (Space 2)) := ⟨closedY,fun h => boundary.2 (interior_mono inter_subset_left h)⟩
  obtain ⟨n,unit,ends,bound⟩ := sphere_section_at_boundary K full gen bd inside
  exact ⟨n, flat.chord_of_gap (full.mono (interior_mono inter_subset_left)) inside unit
    (fun z hz h => (ends z hz h).1)
    (fun z hz => bound z ⟨hz.1,sphere_subset_closedBall hz.2⟩)⟩

/-- Interior and frontier of a set agreeing locally with its supporting half-plane. -/
theorem supporting_halfplane_picture {S : Set (Space 2)} {y n : Space 2}
    (unit : ‖n‖ = 1) (bound : ∀ z ∈ S, ⟪n,z⟫ ≤ ⟪n,y⟫)
    (half : S =ᶠ[𝓝 y] {z | ⟪n,z⟫ ≤ ⟪n,y⟫}) :
    ∀ᶠ z in 𝓝 y, (z ∈ S ↔ ⟪n,z⟫ ≤ ⟪n,y⟫) ∧
      (z ∈ interior S ↔ ⟪n,z⟫ < ⟪n,y⟫) ∧ (z ∈ frontier S ↔ ⟪n,z⟫ = ⟪n,y⟫) := by
  have sub : closure S ⊆ {z | ⟪n,z⟫ ≤ ⟪n,y⟫} :=
    closure_minimal (fun z hz => bound z hz) (isClosed_le (innerSL ℝ n).continuous continuous_const)
  filter_upwards [half.eventually_nhds] with z eq
  have localEq : S =ᶠ[𝓝 z] {z | ⟪n,z⟫ ≤ ⟪n,y⟫} := eq
  have mem : z ∈ S ↔ ⟪n,z⟫ ≤ ⟪n,y⟫ := Iff.of_eq localEq.self_of_nhds
  have int := localEq.mem_interior_iff
  rw [interior_chord_halfspace unit] at int
  refine ⟨mem, int, ?_⟩
  constructor
  · intro front
    exact (sub front.1).eq_of_not_lt (fun lt => front.2 (int.mpr lt))
  · intro e
    exact ⟨subset_closure (mem.mpr e.le),fun hi => e.not_lt (int.mp hi)⟩

namespace LocalChord

variable {S : Set (Space 2)} {y n : Space 2}

/-- On one ball the strict sides are respectively interior and exterior,
and precisely the line is frontier. All three equivalences use the original flat. -/
theorem picture (h : LocalChord S y n) :
    ∀ᶠ z in 𝓝 y, ‖z‖ < 1 ∧ (z ∈ S ↔ ⟪n,z⟫ ≤ ⟪n,y⟫) ∧
      (z ∈ interior S ↔ ⟪n,z⟫ < ⟪n,y⟫) ∧ (z ∈ frontier S ↔ ⟪n,z⟫ = ⟪n,y⟫) :=
  ((continuous_norm.continuousAt.eventually_lt continuousAt_const) h.inside).and
    (supporting_halfplane_picture h.unit h.bound h.halfDisk)

theorem two_open_half_disks (h : LocalChord S y n) :
    ∃ r > 0, ball y r ⊆ ball 0 1 ∧ ∀ z ∈ ball y r,
      (z ∈ interior S ↔ ⟪n,z⟫ < ⟪n,y⟫) ∧ (z ∉ S ↔ ⟪n,y⟫ < ⟪n,z⟫) ∧
      (z ∈ frontier S ↔ ⟪n,z⟫ = ⟪n,y⟫) := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp h.picture
  exact ⟨r,hr,fun z hz => mem_ball_zero_iff.mpr (sub hz).1,fun z hz => by
    obtain ⟨_,mem,int,fr⟩ := sub hz
    exact ⟨int,mem.not.trans not_le,fr⟩⟩

theorem frontier (h : LocalChord S y n) : y ∈ frontier S :=
  h.picture.self_of_nhds.2.2.2.mpr rfl

/-- Any other interior point of the same chord has the same half-disc. -/
theorem rebase (h : LocalChord S y n) (cv : Convex ℝ S) (full : (interior S).Nonempty)
    {z : Space 2} (inside : ‖z‖ < 1) (eq : ⟪n,z⟫ = ⟪n,y⟫) : LocalChord S z n := by
  have bound := fun p hp => (h.bound p hp).trans_eq eq.symm
  have line := fun p small (atLine : ⟪n,p⟫ = ⟪n,z⟫) => h.section_mem p small (atLine.trans eq)
  exact ⟨inside,h.unit,bound,line,halfDisk_of_section cv full inside h.unit bound line⟩

/-- A supporting chord has exactly one outward unit normal at each of
its interior points. Test the two half-spaces in the direction m − n. -/
theorem normal_eq_of_bound (h : LocalChord S y n) {m : Space 2} (unit : ‖m‖ = 1)
    (bound : ∀ z ∈ S, ⟪m,z⟫ ≤ ⟪m,y⟫) : n = m := by
  let H : Set (Space 2) := {z | ⟪n,z⟫ ≤ ⟪n,y⟫}
  let M := innerSL ℝ m
  have loc : IsLocalMaxOn M H y := by
    filter_upwards [h.halfDisk.filter_mono (nhdsWithin_le_nhds : 𝓝[H] y ≤ 𝓝 y),
      self_mem_nhdsWithin] with z eq hz
    exact bound z (eq.mpr hz)
  have atY : y ∈ H := show ⟪n,y⟫ ≤ ⟪n,y⟫ from le_rfl
  have glob := IsMaxOn.of_isLocalMaxOn_of_concaveOn atY loc
    (M.toLinearMap.concaveOn (convex_halfSpace_le (innerSL ℝ n).toLinearMap.isLinear _))
  have nn : ⟪n,n⟫ = 1 := inner_self_eq_one_of_norm_eq_one h.unit
  have mm : ⟪m,m⟫ = 1 := inner_self_eq_one_of_norm_eq_one unit
  have cs : ⟪n,m⟫ ≤ 1 := by simpa [h.unit,unit] using real_inner_le_norm n m
  have side : y+(m-n) ∈ H := by
    change ⟪n,y+(m-n)⟫ ≤ ⟪n,y⟫
    rw [inner_add_right,inner_sub_right,nn]; linarith
  have test : ⟪m,y+(m-n)⟫ ≤ ⟪m,y⟫ := glob side
  rw [inner_add_right,inner_sub_right,mm,real_inner_comm n m] at test
  have sq := norm_sub_sq_real n m
  rw [h.unit,unit] at sq
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith only [sq,test,cs]

/-- In some neighborhood every point on any boundary chord belongs to
this very chord. This proves disjointness and local isolation together. -/
theorem isolated (h : LocalChord S y n) (cv : Convex ℝ S) (full : (interior S).Nonempty) :
    ∀ᶠ z in 𝓝 y, ∀ m, LocalChord S z m → n = m ∧ ⟪n,z⟫ = ⟪n,y⟫ := by
  filter_upwards [h.picture] with z hz
  intro m hm
  have eq := hz.2.2.2.mp hm.frontier
  exact ⟨(h.rebase cv full hz.1 eq).normal_eq_of_bound hm.unit hm.bound,eq⟩

end LocalChord

/-- The common wall in the normalized plane, with outward normals on its
boundary. A shared chord records identical oriented half-planes. -/
inductive WallPointType (F G : Set (Space 2)) (y : Space 2) : Prop
  | outside (absent : ∀ᶠ z in 𝓝 y, z ∉ F ∩ G)
  | interior (f : y ∈ interior F) (g : y ∈ interior G)
  | fEdge (n : Space 2) (f : LocalChord F y n) (g : y ∈ interior G)
  | gEdge (n : Space 2) (f : y ∈ interior F) (g : LocalChord G y n)
  | shared (n : Space 2) (f : LocalChord F y n) (g : LocalChord G y n)
  | corner (n m : Space 2) (f : LocalChord F y n) (g : LocalChord G y m)
      (transverse : |⟪n,m⟫| < 1)

private theorem common_chord_or_corner {F G : Set (Space 2)} {y n m}
    (f : LocalChord F y n) (g : LocalChord G y m) (full : (interior (F ∩ G)).Nonempty) :
    n = m ∨ |⟪n,m⟫| < 1 := by
  by_cases same : n = m
  · exact Or.inl same
  right
  obtain ⟨p,hp⟩ := full
  have a := strict_on_interior f.unit f.bound (interior_mono inter_subset_left hp)
  have b := strict_on_interior g.unit g.bound (interior_mono inter_subset_right hp)
  have opp : n + m ≠ 0 := by
    intro eq
    have zero (z : Space 2) : ⟪n,z⟫ + ⟪m,z⟫ = 0 := by rw [← inner_add_left,eq]; simp
    linarith only [zero p,zero y,a,b]
  have d := norm_sub_sq_real n m
  have s := norm_add_sq_real n m
  rw [f.unit,g.unit] at d s
  exact abs_lt.mpr ⟨by linarith only [s,sq_pos_of_pos (norm_pos_iff.mpr opp)],
    by linarith only [d,sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr same))]⟩

/-- Exhaustive local classification from the two boundary-hull hypotheses
and nonempty planar interior of the wall. -/
theorem classify_wall_point {F G : Set (Space 2)} (f : CircleGeneratedFlat F)
    (g : CircleGeneratedFlat G) (full : (interior ((F ∩ G) ∩ ball 0 1)).Nonempty)
    {y : Space 2} (inside : ‖y‖ < 1) : WallPointType F G y := by
  have nb : ball 0 1 ∈ 𝓝 y := isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr inside)
  by_cases member : y ∈ F ∩ G
  · have choose {S : Set (Space 2)} (flat : CircleGeneratedFlat S) (sub : F ∩ G ⊆ S) :
        y ∈ interior S ∨ ∃ n, LocalChord S y n := by
      by_cases int : y ∈ interior S
      · exact Or.inl int
      · exact Or.inr (flat.chord_at_frontier
          (full.mono (interior_mono (inter_subset_inter sub ball_subset_closedBall))) inside
          ⟨subset_closure (sub member),int⟩)
    obtain fi | ⟨n,fn⟩ := choose f inter_subset_left
    · obtain gi | ⟨m,gm⟩ := choose g inter_subset_right
      · exact .interior fi gi
      · exact .gEdge m fi gm
    · obtain gi | ⟨m,gm⟩ := choose g inter_subset_right
      · exact .fEdge n fn gi
      rcases common_chord_or_corner fn gm (full.mono (interior_mono inter_subset_left)) with rfl | tr
      · exact .shared _ fn gm
      · exact .corner _ _ fn gm tr
  · apply WallPointType.outside
    have cl := f.closedCut.inter g.closedCut
    have out : y ∉ (F ∩ closedBall 0 1) ∩ (G ∩ closedBall 0 1) :=
      fun h => member ⟨h.1.1,h.2.1⟩
    filter_upwards [cl.isOpen_compl.mem_nhds out, nb] with z hz small
    exact fun h => hz ⟨⟨h.1,ball_subset_closedBall small⟩,⟨h.2,ball_subset_closedBall small⟩⟩

/-- Direction on the n-chord pointing strictly into the m-flat. -/
def cornerDirection (n m : Space 2) : Space 2 := ⟪n,m⟫ • n - m

private theorem corner_direction_values {n m : Space 2} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (tr : |⟪n,m⟫| < 1) :
    ⟪n,cornerDirection n m⟫ = 0 ∧ ⟪m,cornerDirection n m⟫ < 0 := by
  have nn : ⟪n,n⟫ = 1 := inner_self_eq_one_of_norm_eq_one hn
  have mm : ⟪m,m⟫ = 1 := inner_self_eq_one_of_norm_eq_one hm
  have lo := (abs_lt.mp tr).1
  have hi := (abs_lt.mp tr).2
  simp only [cornerDirection,inner_sub_right,real_inner_smul_right,nn,mm,mul_one,sub_self,true_and]
  rw [real_inner_comm n m]
  nlinarith only [mul_pos (sub_pos.mpr hi) (show 0 < 1+⟪n,m⟫ by linarith only [lo])]

/-- The angle between the two inward-pointing boundary rays is strictly
between zero and π. -/
theorem corner_opening {n m : Space 2} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (tr : |⟪n,m⟫| < 1) :
    InnerProductGeometry.angle (cornerDirection n m) (cornerDirection m n) ∈ Ioo 0 Real.pi := by
  have tr' : |⟪m,n⟫| < 1 := (real_inner_comm m n) ▸ tr
  have tangent := (corner_direction_values hn hm tr).1
  have crosses := (corner_direction_values hm hn tr').2
  have independent (t : ℝ) : cornerDirection m n ≠ t • cornerDirection n m := by
    intro eq
    rw [eq,real_inner_smul_right,tangent,mul_zero] at crosses
    exact crosses.false
  refine ⟨(InnerProductGeometry.angle_nonneg ..).lt_of_ne' ?_,
    (InnerProductGeometry.angle_le_pi ..).lt_of_ne ?_⟩
  · intro h
    obtain ⟨_,t,_,eq⟩ := InnerProductGeometry.angle_eq_zero_iff.mp h
    exact independent t eq
  · intro h
    obtain ⟨_,t,_,eq⟩ := InnerProductGeometry.angle_eq_pi_iff.mp h
    exact independent t eq

private theorem parametrize_chord {n m y z : Space 2} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (tr : |⟪n,m⟫| < 1) (line : ⟪n,z⟫ = ⟪n,y⟫) :
    ∃ t : ℝ, z = y+t • cornerDirection n m := by
  let N := (innerSL ℝ n).toLinearMap
  have nz : N ≠ 0 := by
    intro eq
    have bad : N n = 0 := eq ▸ rfl
    exact zero_ne_one (bad.symm.trans (inner_self_eq_one_of_norm_eq_one hn))
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero nz
  rw [finrank_euclideanSpace,Fintype.card_fin] at dim
  obtain ⟨tangent,neg⟩ := corner_direction_values hn hm tr
  have dn : cornerDirection n m ≠ 0 := fun eq => by simp [eq] at neg
  have span : ℝ ∙ cornerDirection n m = N.ker :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr
      (LinearMap.mem_ker.mpr tangent)) (by rw [finrank_span_singleton dn]; omega)
  have ker : z-y ∈ N.ker := LinearMap.mem_ker.mpr (by
    change ⟪n,z-y⟫ = 0; rw [inner_sub_right,line,sub_self])
  rw [← span, Submodule.mem_span_singleton] at ker
  obtain ⟨t,eq⟩ := ker
  exact ⟨t,by rw [eq]; abel⟩

/-- Transverse supporting lines through y intersect exactly at y. -/
theorem corner_lines_meet_once {n m y z : Space 2} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (tr : |⟪n,m⟫| < 1) (first : ⟪n,z⟫ = ⟪n,y⟫) (second : ⟪m,z⟫ = ⟪m,y⟫) : z = y := by
  obtain ⟨t,eq⟩ := parametrize_chord hn hm tr first
  rw [eq,inner_add_right,real_inner_smul_right] at second
  have zero : t * ⟪m,cornerDirection n m⟫ = 0 := by linarith
  have ht := (mul_eq_zero.mp zero).resolve_right (corner_direction_values hn hm tr).2.ne
  simpa [ht] using eq

/-- The strict side of a corner is an open ray on the first chord. -/
theorem corner_side_ray {n m y z : Space 2} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (tr : |⟪n,m⟫| < 1) :
    (⟪n,z⟫ = ⟪n,y⟫ ∧ ⟪m,z⟫ < ⟪m,y⟫) ↔ ∃ t > (0:ℝ), z = y+t • cornerDirection n m := by
  obtain ⟨tangent,neg⟩ := corner_direction_values hn hm tr
  constructor
  · rintro ⟨level,below⟩
    obtain ⟨t,eq⟩ := parametrize_chord hn hm tr level
    rw [eq,inner_add_right,real_inner_smul_right] at below
    exact ⟨t,pos_of_mul_neg_left (show t * ⟪m,cornerDirection n m⟫ < 0 by linarith) neg.le,eq⟩
  · rintro ⟨t,ht,rfl⟩
    simp only [inner_add_right,real_inner_smul_right,tangent,mul_zero,add_zero,true_and]
    linarith only [mul_neg_of_pos_of_neg ht neg]

/-- Two transverse local supporting half-planes cut out a sector inside any
prescribed neighborhood. Its boundary rays lie in the opposite interiors. -/
theorem corner_sector_in {F G D : Set (Space 2)} {y n m : Space 2} (nb : D ∈ 𝓝 y)
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (tr : |⟪n,m⟫| < 1)
    (bf : ∀ z ∈ F, ⟪n,z⟫ ≤ ⟪n,y⟫) (bg : ∀ z ∈ G, ⟪m,z⟫ ≤ ⟪m,y⟫)
    (hf : F =ᶠ[𝓝 y] {z | ⟪n,z⟫ ≤ ⟪n,y⟫}) (hg : G =ᶠ[𝓝 y] {z | ⟪m,z⟫ ≤ ⟪m,y⟫}) :
    ∃ r > 0, ball y r ⊆ D ∧ ∀ z ∈ ball y r,
      (z ∈ F ∩ G ↔ ⟪n,z⟫ ≤ ⟪n,y⟫ ∧ ⟪m,z⟫ ≤ ⟪m,y⟫) ∧
      (z ∈ interior (F ∩ G) ↔ ⟪n,z⟫ < ⟪n,y⟫ ∧ ⟪m,z⟫ < ⟪m,y⟫) ∧
      (z ∈ frontier F ∩ interior G ↔ ∃ t > (0:ℝ), z = y+t • cornerDirection n m) ∧
      (z ∈ frontier G ∩ interior F ↔ ∃ t > (0:ℝ), z = y+t • cornerDirection m n) ∧
      (z ∈ frontier (F ∩ G) ↔ z = y ∨ z ∈ frontier F ∩ interior G ∨
        z ∈ frontier G ∩ interior F) := by
  have tr' : |⟪m,n⟫| < 1 := (real_inner_comm m n) ▸ tr
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (Filter.Eventually.and nb
    ((supporting_halfplane_picture hn bf hf).and (supporting_halfplane_picture hm bg hg)))
  refine ⟨r,hr,fun z hz => (sub hz).1,?_⟩
  intro z hz
  obtain ⟨_,⟨fm,fi,fb⟩,⟨gm,gi,gb⟩⟩ := sub hz
  have mem := and_congr fm gm
  have int : z ∈ interior (F ∩ G) ↔ ⟪n,z⟫ < ⟪n,y⟫ ∧ ⟪m,z⟫ < ⟪m,y⟫ := by
    rw [interior_inter]; exact and_congr fi gi
  refine ⟨mem,int,(and_congr fb gi).trans (corner_side_ray hn hm tr),
    (and_congr gb fi).trans (corner_side_ray hm hn tr'),?_⟩
  constructor
  · intro front
    have inH (S : Set (Space 2)) (v : Space 2) (bound : ∀ w ∈ S, ⟪v,w⟫ ≤ ⟪v,y⟫) (inc : F ∩ G ⊆ S) :
        ⟪v,z⟫ ≤ ⟪v,y⟫ := closure_minimal (fun w hw => bound w (inc hw))
          (isClosed_le (innerSL ℝ v).continuous continuous_const) front.1
    rcases (inH F n bf inter_subset_left).lt_or_eq with nf | nf <;>
      rcases (inH G m bg inter_subset_right).lt_or_eq with mg | mg
    · exact False.elim (front.2 (int.mpr ⟨nf,mg⟩))
    · exact Or.inr (Or.inr ⟨gb.mpr mg,fi.mpr nf⟩)
    · exact Or.inr (Or.inl ⟨fb.mpr nf,gi.mpr mg⟩)
    · exact Or.inl (corner_lines_meet_once hn hm tr nf mg)
  · rintro (rfl | fg | gf)
    · exact ⟨subset_closure (mem.mpr ⟨le_rfl,le_rfl⟩),fun h => (lt_irrefl _) (int.mp h).1⟩
    · have a := fb.mp fg.1
      exact ⟨subset_closure ⟨fm.mpr a.le,interior_subset fg.2⟩,
        fun h => fg.1.2 (interior_mono inter_subset_left h)⟩
    · have b := gb.mp gf.1
      exact ⟨subset_closure ⟨interior_subset gf.2,gm.mpr b.le⟩,
        fun h => gf.1.2 (interior_mono inter_subset_right h)⟩

/-- The sector in the normalized disc. -/
theorem corner_sector {F G : Set (Space 2)} {y n m : Space 2}
    (f : LocalChord F y n) (g : LocalChord G y m) (tr : |⟪n,m⟫| < 1) :
    ∃ r > 0, ball y r ⊆ ball 0 1 ∧ ∀ z ∈ ball y r,
      (z ∈ F ∩ G ↔ ⟪n,z⟫ ≤ ⟪n,y⟫ ∧ ⟪m,z⟫ ≤ ⟪m,y⟫) ∧
      (z ∈ interior (F ∩ G) ↔ ⟪n,z⟫ < ⟪n,y⟫ ∧ ⟪m,z⟫ < ⟪m,y⟫) ∧
      (z ∈ frontier F ∩ interior G ↔ ∃ t > (0:ℝ), z = y+t • cornerDirection n m) ∧
      (z ∈ frontier G ∩ interior F ↔ ∃ t > (0:ℝ), z = y+t • cornerDirection m n) ∧
      (z ∈ frontier (F ∩ G) ↔ z = y ∨ z ∈ frontier F ∩ interior G ∨
        z ∈ frontier G ∩ interior F) :=
  corner_sector_in (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr f.inside)) f.unit g.unit tr
    f.bound g.bound f.halfDisk g.halfDisk

/-- The shared-chord wall itself has the same full chord and the same
closed half-disc. This also gives its strict sides and frontier via picture. -/
theorem shared_chord {F G : Set (Space 2)} {y n : Space 2}
    (f : LocalChord F y n) (g : LocalChord G y n) : LocalChord (F ∩ G) y n := by
  refine ⟨f.inside,f.unit,fun z hz => f.bound z hz.1,
    fun z hz eq => ⟨f.section_mem z hz eq,g.section_mem z hz eq⟩,?_⟩
  filter_upwards [f.halfDisk,g.halfDisk] with z hf hg
  apply propext
  exact ⟨fun hz => hf.mp hz.1,fun inside => ⟨hf.mpr inside,hg.mpr inside⟩⟩

/-- On any disc meeting no other boundary chord the half-disc description
holds all the way to its rim. -/
theorem half_disk_on_isolating_ball {S : Set (Space 2)} (flat : CircleGeneratedFlat S)
    (full : (interior (S ∩ closedBall 0 1)).Nonempty) {y n : Space 2} (ch : LocalChord S y n)
    {r : ℝ} (hr : 0 < r) (sub : ball y r ⊆ ball 0 1)
    (alone : ∀ z ∈ ball y r, ∀ m, LocalChord S z m → ⟪n,z⟫ = ⟪n,y⟫) :
    S ∩ ball y r = {z | ⟪n,z⟫ ≤ ⟪n,y⟫} ∩ ball y r := by
  let A := ball y r ∩ {z : Space 2 | ⟪n,z⟫ < ⟪n,y⟫}
  have conn : IsPreconnected A := ((convex_ball y r).inter
    (convex_halfSpace_lt (innerSL ℝ n).toLinearMap.isLinear _)).isPreconnected
  have hits : (A ∩ interior S).Nonempty := by
    let path (t : ℝ) := y - t • n
    have atZero : path 0 = y := by simp [path]
    have cont : Continuous path := continuous_const.sub (continuous_id.smul continuous_const)
    have near : Tendsto path (𝓝 0) (𝓝 y) := atZero ▸ cont.continuousAt.tendsto (x := 0)
    have pointData : ∀ᶠ z in 𝓝 y, z ∈ ball y r ∧ (z ∈ interior S ↔ ⟪n,z⟫ < ⟪n,y⟫) :=
      (ch.picture.and (ball_mem_nhds y hr)).mono fun z h => ⟨h.2,h.1.2.2.1⟩
    have localData : ∀ᶠ t in 𝓝 (0:ℝ), path t ∈ ball y r ∧
        (path t ∈ interior S ↔ ⟪n,path t⟫ < ⟪n,y⟫) := near pointData
    obtain ⟨t,positive,info⟩ := (Filter.Eventually.and
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)
      (localData.filter_mono nhdsWithin_le_nhds)).exists
    have low : ⟪n,path t⟫ < ⟪n,y⟫ := by
      rw [show path t = y-t • n from rfl,inner_sub_right,real_inner_smul_right,
        inner_self_eq_one_of_norm_eq_one ch.unit,mul_one]
      linarith
    exact ⟨path t,⟨info.1,low⟩,info.2.mpr low⟩
  have inS : A ⊆ interior S := conn.subset_of_closure_inter_subset isOpen_interior hits (by
    intro z hz
    by_contra out
    have bd : z ∈ frontier S := ⟨closure_mono interior_subset hz.1,out⟩
    obtain ⟨m,hm⟩ := flat.chord_at_frontier full (mem_ball_zero_iff.mp (sub hz.2.1)) bd
    exact (ne_of_lt hz.2.2) (alone z hz.2.1 m hm))
  ext z
  refine ⟨fun hz => ⟨ch.bound z hz.1,hz.2⟩, fun hz => ⟨?_,hz.2⟩⟩
  rcases (show ⟪n,z⟫ ≤ ⟪n,y⟫ from hz.1).lt_or_eq with lt | eq
  · exact interior_subset (inS ⟨hz.2,lt⟩)
  · exact ch.section_mem z (mem_ball_zero_iff.mp (sub hz.2)).le eq

/-- Index open chords by their oriented line, so each nonempty member of
the family occurs exactly once. The ambient type is the open disc. -/
def openWallChord (S : Set (Space 2)) (line : Space 2 × ℝ) : Set (ball (0 : Space 2) 1) :=
  {z | LocalChord S z.1 line.1 ∧ ⟪line.1,z.1⟫ = line.2}

theorem openWallChord_eq_line {S : Set (Space 2)} (flat : CircleGeneratedFlat S)
    (full : (interior S).Nonempty) {k : Space 2 × ℝ} (nonempty : (openWallChord S k).Nonempty) :
    openWallChord S k = {z : ball (0 : Space 2) 1 | ⟪k.1,z.1⟫ = k.2} := by
  obtain ⟨p,hp⟩ := nonempty
  exact Set.ext fun z => ⟨fun hz => hz.2,fun hz => ⟨hp.1.rebase flat.convex full
    (mem_ball_zero_iff.mp z.2) (hz.trans hp.2.symm),hz⟩⟩

/-- Disjoint, locally finite decomposition of the relative boundary in the
open disc. No cardinality restriction is imposed on the circle contacts. -/
theorem CircleGeneratedFlat.chord_decomposition {S} (flat : CircleGeneratedFlat S)
    (full : (interior (S ∩ closedBall 0 1)).Nonempty) :
    (⋃ k, openWallChord S k) = {z : ball (0 : Space 2) 1 | z.1 ∈ frontier S} ∧
    (∀ k l, k ≠ l → Disjoint (openWallChord S k) (openWallChord S l)) ∧
    LocallyFinite (openWallChord S) := by
  have unique {z : ball (0 : Space 2) 1} {k l : Space 2 × ℝ}
      (a : z ∈ openWallChord S k) (b : z ∈ openWallChord S l) : k = l := by
    have hn := a.1.normal_eq_of_bound b.1.unit b.1.bound
    exact Prod.ext hn (a.2.symm.trans ((congrArg (fun n : Space 2 => ⟪n,z.1⟫) hn).trans b.2))
  refine ⟨Set.ext fun z => ?_,fun k l ne => Set.disjoint_left.mpr fun _ hk hl => ne (unique hk hl),?_⟩
  · constructor
    · intro h
      obtain ⟨k,hk⟩ := mem_iUnion.mp h
      exact hk.1.frontier
    · intro bd
      obtain ⟨n,ch⟩ := flat.chord_at_frontier full (mem_ball_zero_iff.mp z.2) bd
      exact mem_iUnion.mpr ⟨(n,⟪n,z.1⟫),ch,rfl⟩
  · intro y
    by_cases bd : y.1 ∈ frontier S
    · obtain ⟨n,ch⟩ := flat.chord_at_frontier full (mem_ball_zero_iff.mp y.2) bd
      obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (ch.isolated flat.convex
        (full.mono (interior_mono inter_subset_left)))
      refine ⟨ball y r,ball_mem_nhds _ hr,(finite_singleton (n,⟪n,y.1⟫)).subset ?_⟩
      rintro k ⟨z,hk,hz⟩
      obtain ⟨normals,level⟩ := sub (show z.1 ∈ ball y.1 r from hz) k.1 hk.1
      exact Prod.ext normals.symm (hk.2.symm.trans ((congrArg
        (fun m : Space 2 => ⟪m,z.1⟫) normals.symm).trans level))
    · let U : Set (ball (0 : Space 2) 1) := Subtype.val ⁻¹' (frontier S)ᶜ
      refine ⟨U,(isClosed_frontier.isOpen_compl.preimage continuous_subtype_val).mem_nhds bd,
        finite_empty.subset ?_⟩
      rintro k ⟨z,hk,hz⟩
      exact (hz hk.1.frontier).elim

end AFEquality.Parabolic
