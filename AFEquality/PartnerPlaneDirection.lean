/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.TransversePartnerFlat
import AFEquality.DenseFlatProbes

/-! On the flat chord of a null extreme point every planar partner flat
contains the direction of the chord. -/

noncomputable section
namespace AFEquality.Extrusion
open Set Metric MeasureTheory Module Parabolic

theorem partner_plane_contains_base (i : Fin 4) (K L J : Body 4)
    {R : ℝ} (T : Submodule ℝ (Space 3)) (rank : finrank ℝ T=1)
    (zero : (mixedAreaMeasure (![K,L,J] : Fin 3 → Body 4)).toMeasure (gnomonic i '' ball 0 R)=0)
    (along : ∀ y ∈ T, y ∈ ball 0 R →
      gnomonic i y ∈ (mixedAreaMeasure (![ballBody _,L,J] : Fin 3 → Body 4)).toMeasure.support ∧
      symmetricFlatDirections (chartFunction i K) y = T)
    {a : Space 3} (atT : a ∈ T) (atBall : a ∈ ball 0 R)
    (plane : finrank ℝ (Submodule.span ℝ (symmetricFlatDirections (chartFunction i L) a))=2) :
    T ≤ Submodule.span ℝ (symmetricFlatDirections (chartFunction i L) a) := by
  let f := chartFunction i L
  let V := Submodule.span ℝ (symmetricFlatDirections f a)
  have fc := convexOn_chartFunction i L
  obtain ⟨p,hp⟩ := subgradOn_nonempty isOpen_univ fc (mem_univ a)
  let C := contactSet univ f p
  have cv : Convex ℝ C := convex_contactSet fc p
  have ha : a ∈ C := ⟨trivial,hp⟩
  have germs : V=lineGerms C cv a ha := by
    dsimp only [V]
    rw [← flatDirectionsOn_univ,flatDirectionsOn_eq_lineGerms fc (mem_univ a) hp,Submodule.span_eq]
  obtain ⟨n,_,ker⟩ := Separator.exists_normal_of_codim_one V (by change finrank ℝ V+1=_; rw [plane]; simp)
  obtain ⟨r,hr,disc⟩ := Metric.mem_nhds_iff.mp (Separator.relative_patch_of_lineGerms cv ha V germs.le)
  let Ω := ball a r ∩ ball (0 : Space 3) R
  have op : IsOpen Ω := isOpen_ball.inter isOpen_ball
  have base : a ∈ Ω := ⟨mem_ball_self hr,atBall⟩
  obtain ⟨s,hs,ballSub⟩ := Metric.isOpen_iff.mp op a base
  let ρ := s/2
  have positive : 0<ρ := by dsimp [ρ]; positivity
  have sub : closedBall a ρ ⊆ Ω := (closedBall_subset_ball (show ρ<s by dsimp [ρ]; linarith)).trans ballSub
  have minor (x) (_ : x ∈ Ω) : p x+(f a-p a) ≤ f x := by
    have bound := hp x (mem_univ _)
    rw [map_sub] at bound; linarith
  have same (y) (hy : y ∈ Ω) (eq : n y=n a) : f y=p y+(f a-p a) := by
    have flat : y-a ∈ V := by rw [← ker]; change n (y-a)=0; simp [eq]
    let d : V := ⟨y-a,flat⟩
    have small : d ∈ ball 0 r := mem_ball_zero_iff.mpr (mem_ball_iff_norm.mp hy.1)
    have active := disc small
    change a+(y-a) ∈ C at active
    rw [add_sub_cancel] at active
    linarith only [contact_intercept active ha]
  obtain ⟨d,hd,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show T≠⊥ by intro e; rw [e,finrank_bot] at rank; omega)
  let v := SubspaceProduct.unitDirection d ne
  have vt : v.val ∈ T := T.smul_mem _ hd
  have vn : v.val ≠ 0 := fun h => by simpa [h] using mem_sphere_zero_iff_norm.mp v.property
  have span : ℝ ∙ v.val = T := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem ..).mpr vt) (by rw [rank,finrank_span_singleton vn])
  have subD : ball a ρ ⊆ ball (0 : Space 3) R := (ball_subset_closedBall.trans sub).trans inter_subset_right
  have nzero := exclude_transverse_partner_plane i K L J a positive v op
    ((convex_ball a r).inter (convex_ball 0 R)) sub n p (f a-p a) minor same
    (measure_mono_null (image_mono subD) zero) (fun t ht => by
      have le : a+t • v.val ∈ ball a ρ := by
        rw [mem_ball,dist_eq_norm]; simpa [norm_smul,mem_sphere_zero_iff_norm.mp v.property] using ht
      have h := along _ (T.add_mem atT (T.smul_mem t vt)) (subD le)
      exact ⟨h.1,by rw [h.2,span]⟩)
  rw [← span]
  apply (Submodule.span_singleton_le_iff_mem ..).mpr
  change v.val ∈ V
  rw [← ker]
  exact nzero

/-- The statement on the whole chord produced by a null extreme
direction. It holds for either partner after interchanging their labels. -/
theorem null_chord_partner_planes (i : Fin 4) (K L J : Body 4) {R : ℝ} (hR : 0<R)
    (ext : gnomonic i 0 ∈ extremeDirections (![K,L,J] : Fin 3 → Body 4))
    (zero : (mixedAreaMeasure (![K,L,J] : Fin 3 → Body 4)).toMeasure (gnomonic i '' ball 0 R)=0) :
    let T := Submodule.span ℝ (symmetricFlatDirections (chartFunction i K) 0)
    ∀ a ∈ T, a ∈ ball 0 R →
      finrank ℝ (Submodule.span ℝ (symmetricFlatDirections (chartFunction i L) a))=2 →
      T ≤ Submodule.span ℝ (symmetricFlatDirections (chartFunction i L) a) := by
  obtain ⟨T,rank,along⟩ := null_extreme_flat_chord i K (![L,J] : Fin 2 → Body 4) hR ext zero
  have base := (along 0 T.zero_mem (mem_ball_self hR)).2.2
  intro U
  have eq : U=T := by dsimp only [U]; rw [base,Submodule.span_eq]
  rw [eq]
  exact fun a ha hb plane => partner_plane_contains_base i K L J T rank zero
    (fun y hy h => ⟨(along y hy h).1,(along y hy h).2.2⟩) ha hb plane

end AFEquality.Extrusion
