/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallChordGeometryEndpoints

/-! Local wall classification in the original Euclidean coordinates, at any
disc center and radius. Only the proof of chord existence changes scale. The
normals, neighborhoods, sets, and half-planes in the conclusion are in the
original coordinates. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric
open scoped Topology RealInnerProductSpace

structure CircleGeneratedFlatInBall (c : Space 2) (R : ℝ) (S : Set (Space 2)) : Prop where
  convex : Convex ℝ S
  closedCut : IsClosed (S ∩ closedBall c R)
  generated : S ∩ ball c R ⊆ convexHull ℝ (S ∩ sphere c R)

structure DiscChord (c : Space 2) (R : ℝ) (S : Set (Space 2)) (y n : Space 2) : Prop where
  inside : y ∈ ball c R
  unit : ‖n‖ = 1
  bound : ∀ z ∈ S, ⟪n,z⟫ ≤ ⟪n,y⟫
  section_mem : ∀ z ∈ closedBall c R, ⟪n,z⟫ = ⟪n,y⟫ → z ∈ S
  halfDisk : S =ᶠ[𝓝 y] {z | ⟪n,z⟫ ≤ ⟪n,y⟫}

theorem DiscChord.picture {c R S y n} (ch : DiscChord c R S y n) :
    ∀ᶠ z in 𝓝 y, z ∈ ball c R ∧ (z ∈ S ↔ ⟪n,z⟫ ≤ ⟪n,y⟫) ∧
      (z ∈ interior S ↔ ⟪n,z⟫ < ⟪n,y⟫) ∧ (z ∈ frontier S ↔ ⟪n,z⟫ = ⟪n,y⟫) :=
  Filter.Eventually.and (isOpen_ball.mem_nhds ch.inside) (supporting_halfplane_picture ch.unit ch.bound ch.halfDisk)

/-- Ordinary edges give the ambient closed half-disc for the
intersection wall whenever the opposite flat contains a neighborhood. -/
theorem DiscChord.inter_interior {c R F G y n} (ch : DiscChord c R F y n) (hg : y ∈ interior G) :
    (F ∩ G : Set (Space 2)) =ᶠ[𝓝 y] {z | ⟪n,z⟫ ≤ ⟪n,y⟫} := by
  filter_upwards [ch.halfDisk,mem_interior_iff_mem_nhds.mp hg] with z hz zg
  exact propext ⟨fun h => hz.mp h.1, fun h => ⟨hz.mpr h,zg⟩⟩

theorem DiscChord.shared {c R F G y n} (f : DiscChord c R F y n) (g : DiscChord c R G y n) :
    DiscChord c R (F ∩ G) y n := by
  refine ⟨f.inside,f.unit,fun z hz => f.bound z hz.1,
    fun z hz eq => ⟨f.section_mem z hz eq,g.section_mem z hz eq⟩,?_⟩
  filter_upwards [f.halfDisk,g.halfDisk] with z hf hg
  exact propext ⟨fun h => hf.mp h.1,fun h => ⟨hf.mpr h,hg.mpr h⟩⟩

inductive WallPointTypeInBall (c : Space 2) (R : ℝ) (F G : Set (Space 2)) (y : Space 2) : Prop
  | outside (absent : ∀ᶠ z in 𝓝 y, z ∉ F ∩ G)
  | interior (f : y ∈ interior F) (g : y ∈ interior G)
  | fEdge (n : Space 2) (f : DiscChord c R F y n) (g : y ∈ interior G)
  | gEdge (n : Space 2) (f : y ∈ interior F) (g : DiscChord c R G y n)
  | shared (n : Space 2) (f : DiscChord c R F y n) (g : DiscChord c R G y n)
  | corner (n m : Space 2) (f : DiscChord c R F y n) (g : DiscChord c R G y m)
      (transverse : |⟪n,m⟫| < 1)

/-- The ambient version of the classification for use with measures in a
fixed chart. The two input sets need only be closed on the closed disc. -/
theorem classify_wall_point_in_ball {c : Space 2} {R : ℝ} {F G : Set (Space 2)}
    (f : CircleGeneratedFlatInBall c R F) (g : CircleGeneratedFlatInBall c R G)
    (full : (interior ((F ∩ G) ∩ ball c R)).Nonempty)
    {y : Space 2} (inside : y ∈ ball c R) : WallPointTypeInBall c R F G y := by
  have pos : 0 < R := dist_nonneg.trans_lt (mem_ball.mp inside)
  let e := (AffineEquiv.homothetyUnitsMulHom (0 : Space 2) (Units.mk0 R pos.ne')).trans
    (AffineEquiv.constVAdd ℝ (Space 2) c)
  let H := e.toContinuousAffineEquiv.toHomeomorph
  have eval (x : Space 2) : e x = c + R • x := by simp [e,AffineMap.homothety_apply]
  have distE (x : Space 2) : dist (e x) c = R*‖x‖ := by
    rw [eval,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg pos.le]
  have openB : e ⁻¹' ball c R = ball 0 1 := by
    ext x
    change dist (e x) c < R ↔ _
    rw [distE,mem_ball_zero_iff]
    simpa only [mul_one] using (mul_lt_mul_iff_right₀ pos : R*‖x‖ < R*1 ↔ ‖x‖ < 1)
  have closedB : e ⁻¹' closedBall c R = closedBall 0 1 := by
    ext x
    change dist (e x) c ≤ R ↔ _
    rw [distE,mem_closedBall_zero_iff]
    simpa only [mul_one] using (mul_le_mul_iff_right₀ pos : R*‖x‖ ≤ R*1 ↔ ‖x‖ ≤ 1)
  have ringB : e ⁻¹' sphere c R = sphere 0 1 := by
    ext x
    change dist (e x) c = R ↔ _
    rw [distE,mem_sphere_zero_iff_norm]
    simpa only [mul_one] using (mul_right_inj' pos.ne' : R*‖x‖ = R*1 ↔ ‖x‖ = 1)
  have pull {S} (flat : CircleGeneratedFlatInBall c R S) : CircleGeneratedFlat (e ⁻¹' S) := by
    refine ⟨flat.convex.affine_preimage e.toAffineMap,?_,?_⟩
    · rw [← closedB,← preimage_inter]
      exact flat.closedCut.preimage H.continuous
    · rw [← openB,← ringB,← preimage_inter,← preimage_inter]
      have hull : e ⁻¹' convexHull ℝ (S ∩ sphere c R) =
          convexHull ℝ (e ⁻¹' (S ∩ sphere c R)) := by
        rw [← e.image_symm,← e.image_symm]
        exact e.symm.toAffineMap.image_convexHull _
      rw [← hull]
      exact preimage_mono flat.generated
  have common : (interior (((e ⁻¹' F) ∩ (e ⁻¹' G)) ∩ ball 0 1)).Nonempty := by
    rw [← openB,← preimage_inter,← preimage_inter]
    change (interior (H ⁻¹' ((F ∩ G) ∩ ball c R))).Nonempty
    rw [← H.preimage_interior]
    exact H.surjective.nonempty_preimage.mpr full
  obtain ⟨x,rfl⟩ := e.surjective y
  have small : ‖x‖ < 1 := mem_ball_zero_iff.mp ((Set.ext_iff.mp openB x).mp inside)
  have int {S : Set (Space 2)} (h : x ∈ interior (e ⁻¹' S)) : e x ∈ interior S := by
    change x ∈ interior (H ⁻¹' S) at h
    rwa [← H.preimage_interior] at h
  have lift {S : Set (Space 2)} {n : Space 2} (ch : LocalChord (e ⁻¹' S) x n) :
      DiscChord c R S (e x) n := by
    have order (a b : Space 2) : ⟪n,e a⟫ ≤ ⟪n,e b⟫ ↔ ⟪n,a⟫ ≤ ⟪n,b⟫ := by
      simp only [eval,inner_add_right,real_inner_smul_right,add_le_add_iff_left,mul_le_mul_iff_right₀ pos]
    refine ⟨inside,ch.unit,?_,?_,?_⟩
    · intro z hz
      obtain ⟨a,rfl⟩ := e.surjective z
      exact (order a x).mpr (ch.bound a hz)
    · intro z hz line
      obtain ⟨a,rfl⟩ := e.surjective z
      exact ch.section_mem _ (mem_closedBall_zero_iff.mp ((Set.ext_iff.mp closedB a).mp hz))
        (((order a x).mp line.le).antisymm ((order x a).mp line.ge))
    · change ∀ᶠ z in 𝓝 (H x), S z = (⟪n,z⟫ ≤ ⟪n,H x⟫)
      rw [← H.map_nhds_eq,eventually_map]
      filter_upwards [ch.halfDisk] with z hz
      exact propext ((Iff.of_eq hz).trans (order z x).symm)
  cases classify_wall_point (pull f) (pull g) common small with
  | outside absent =>
    apply WallPointTypeInBall.outside
    change ∀ᶠ z in 𝓝 (H x), z ∉ F ∩ G
    rwa [← H.map_nhds_eq,eventually_map]
  | interior hf hg => exact .interior (int hf) (int hg)
  | fEdge n hf hg => exact .fEdge n (lift hf) (int hg)
  | gEdge n hf hg => exact .gEdge n (int hf) (lift hg)
  | shared n hf hg => exact .shared n (lift hf) (lift hg)
  | corner n m hf hg tr => exact .corner n m (lift hf) (lift hg) tr

/-- At every interior point of a nondegenerate boundary segment, the wall
is locally a single closed half-disc with outward normal perpendicular to
the segment. In particular the vertex of a transverse corner is excluded. -/
theorem wall_segment_support {c : Space 2} {R : ℝ} {F G : Set (Space 2)}
    (f : CircleGeneratedFlatInBall c R F) (g : CircleGeneratedFlatInBall c R G)
    (full : (interior ((F ∩ G) ∩ ball c R)).Nonempty) {a b y : Space 2} (ne : a ≠ b)
    (edge : segment ℝ a b ⊆ frontier (F ∩ G) ∩ ball c R) (hy : y ∈ openSegment ℝ a b) :
    ∃ n : Space 2, ‖n‖ = 1 ∧ (∀ z ∈ F ∩ G, ⟪n,z⟫ ≤ ⟪n,y⟫) ∧
      ((F ∩ G : Set (Space 2)) =ᶠ[𝓝 y] {z | ⟪n,z⟫ ≤ ⟪n,y⟫}) ∧ ⟪n,a⟫ = ⟪n,y⟫ ∧ ⟪n,b⟫ = ⟪n,y⟫ := by
  have member {z} (hz : z ∈ segment ℝ a b) : z ∈ F ∩ G := by
    obtain ⟨front,inside⟩ := edge hz
    let K := (F ∩ closedBall c R) ∩ (G ∩ closedBall c R)
    have cl : IsClosed K := f.closedCut.inter g.closedCut
    by_contra out
    have outside : z ∉ K := fun h => out ⟨h.1.1,h.2.1⟩
    obtain ⟨w,⟨hw,wb⟩,fg⟩ := (mem_closure_iff_nhds.mp front.1) (Kᶜ ∩ ball c R)
      (inter_mem (cl.isOpen_compl.mem_nhds outside) (isOpen_ball.mem_nhds inside))
    exact hw ⟨⟨fg.1,ball_subset_closedBall wb⟩,⟨fg.2,ball_subset_closedBall wb⟩⟩
  have ha := member (left_mem_segment ℝ a b)
  have hb := member (right_mem_segment ℝ a b)
  have ySeg := openSegment_subset_segment ℝ a b hy
  obtain ⟨bd,inside⟩ := edge ySeg
  suffices localSide : ∃ n : Space 2, ‖n‖ = 1 ∧ (∀ z ∈ F ∩ G, ⟪n,z⟫ ≤ ⟪n,y⟫) ∧
      ((F ∩ G : Set (Space 2)) =ᶠ[𝓝 y] {z | ⟪n,z⟫ ≤ ⟪n,y⟫}) by
    obtain ⟨n,unit,bound,half⟩ := localSide
    exact ⟨n,unit,bound,half,endpoint_on_support (bound _ ha) (bound _ hb) hy,
      endpoint_on_support (bound _ hb) (bound _ ha) ((openSegment_symm ℝ b a) ▸ hy)⟩
  cases classify_wall_point_in_ball f g full inside with
  | outside out => exact (out.self_of_nhds (member ySeg)).elim
  | interior hf hg =>
    exact (bd.2 (by rw [interior_inter]; exact ⟨hf,hg⟩)).elim
  | fEdge n hf hg => exact ⟨n,hf.unit,fun z hz => hf.bound z hz.1,hf.inter_interior hg⟩
  | gEdge n hf hg => exact ⟨n,hg.unit,fun z hz => hg.bound z hz.2,inter_comm G F ▸ hg.inter_interior hf⟩
  | shared n hf hg =>
    have h := hf.shared hg
    exact ⟨n,h.unit,h.bound,h.halfDisk⟩
  | corner n m hf hg tr =>
    have ex := corner_extreme_of_bounds (member ySeg) hf.unit hg.unit tr hf.bound hg.bound
    obtain ⟨ay,by'⟩ := (mem_extremePoints.mp ex).2 _ ha _ hb hy
    exact (ne (ay.trans by'.symm)).elim

end AFEquality.Parabolic
