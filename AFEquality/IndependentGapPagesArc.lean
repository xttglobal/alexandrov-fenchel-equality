/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.IndependentGapPagesRibbon
import AFEquality.IndependentGapPagesSlope
import AFEquality.IndependentGapPagesTrace

/-! The values of the partner's oblique slope along one ruling
fill a nonempty open interval in every marked neighborhood. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Module RuledQuadric
open scoped Topology

theorem GapNullBall.independent_page_arc {Ω F a R} (S : GapNullBall Ω F a R) {x : Space 3}
    (hx : x∈ball a R) (ex : extremeOn Ω F x) {σ : Equiv.Perm (Fin 3)} (A : IndependentRulingFrame Ω F σ x)
    {δ : ℝ} (dp : 0<δ) :
    ∃ l u : ℝ, l<u ∧ ∀ q∈Ioo l u, ∃ t : ℝ, |t|<δ ∧ extremeOn Ω F (x+t • A.basis 1) ∧
      rulingPageSlope A.basis (A.facing (x+t • A.basis 1) 2)=q := by
  let B := A.basis
  let L (t : ℝ) := x+t • B 1
  let θ (t : ℝ) := rulingPageSlope B (gapUnit (gapFlatSpace Ω (F (σ 2)) (L t))).val
  have distL (t : ℝ) : dist (L t) x=|t| := by simp [L,dist_eq_norm,norm_smul,B,A.unit]
  have lc : Continuous L := by unfold L; fun_prop
  obtain ⟨ρ,pp,orient⟩ := A.neighborhood S hx ex
  let r := min (min (ρ/2) (δ/2)) ((R-dist x a)/8)
  have room : 0<R-dist x a := sub_pos.mpr hx
  have rp : 0<r := lt_min (lt_min (half_pos pp) (half_pos dp)) (by positivity)
  have rρ : r<ρ := ((min_le_left ..).trans (min_le_left ..)).trans_lt (half_lt_self pp)
  have rδ : r<δ := ((min_le_left ..).trans (min_le_right ..)).trans_lt (half_lt_self dp)
  have rr : 4*r<R-dist x a := by dsimp [r]; linarith [min_le_right (min (ρ/2) (δ/2)) ((R-dist x a)/8)]
  let K := Icc (-r) r ∩ {t | extremeOn Ω F (L t)}
  have small {t : ℝ} (ht : t∈Icc (-r) r) : dist (L t) x<R-dist x a := by rw [distL]; linarith [abs_le.mpr ht]
  have ck : IsCompact K := isCompact_Icc.of_isClosed_subset (S.closed_trace hx ex (σ 1) (A.flat 1) (B.ne_zero 1) isClosed_Icc
    (fun t ht => small ht)) inter_subset_left
  have yR {t : ℝ} (ht : t∈Icc (-r) r) : L t∈ball a R := (dist_triangle _ x a).trans_lt (by linarith [small ht])
  have localFrame {t : ℝ} (ht : t∈K) := orient (L t) (show L t∈ball x ρ by
    apply mem_ball.mpr; rw [distL]; exact (abs_le.mpr ht.1).trans_lt rρ) ht.2
  have den {t : ℝ} (ht : t∈K) : B.coord 2 (A.facing (L t) 2)≠0 := by
    have e := (localFrame ht).2 2 2
    simp only [Basis.coord_apply,Basis.repr_self_apply,if_pos rfl] at e
    intro z
    change B.repr (A.facing (L t) 2) 2=0 at z
    change |B.repr (A.facing (L t) 2) 2-1|<1/4 at e
    rw [z] at e; norm_num at e
  have cont : ContinuousOn θ K := by
    intro t ht
    exact (S.pageSlope_continuous (yR ht.1) ht.2 _ B (gapFacing_norm _ _) (gapFacing_mem (S.flat_chord (yR ht.1) ht.2 (σ 2)).1 _)
      (den ht)).comp lc.continuousAt.continuousWithinAt (show MapsTo L K {z | extremeOn Ω F z} from fun _ h => h.2)
  let P (t : ℝ) := gapTangentPlane Ω F (σ 1) (σ 2) (L t)
  have equation (t) (ht : t∈K) : P t=AffineSubspace.mk' x (LinearMap.ker (rulingPageForm B (θ t))) := by
    simpa only [P,θ,IndependentRulingFrame.facing,rulingPageSlope_facing] using S.ruling_page_equation hx ex A (rfl : L t=x+t • B 1)
      (small ht.1) ht.2 (gapFacing_norm _ _) (gapFacing_mem (S.flat_chord (yR ht.1) ht.2 (σ 2)).1 _) (den ht)
  have prop {s t} (hs : s∈K) (ht : t∈K) (st : s<t) (gap : Disjoint (Ioo s t) K) : θ s=θ t := by
    have line : L s∈gapRuling Ω (F (σ 1)) x := AffineSubspace.mem_mk'.mpr (by simpa [L] using (gapFlatSpace Ω (F (σ 1)) x).smul_mem s (A.flat 1))
    have same := ((S.flat_chord hx ex _).2.choose_spec _ line (small hs.1)).1
    have into : B 1∈gapFlatSpace Ω (F (σ 1)) (L s) := same.symm ▸ A.flat 1
    let W := IndependentRulingFrame.ofIndependent (σ:=σ) (A.facing (L s)) (localFrame hs).1
      (fun j => gapFacing_norm _ _) (fun j => gapFacing_mem (S.flat_chord (yR hs.1) hs.2 (σ j)).1 _)
    have bound : t-s < R-dist (L s) a := by
      have a := dist_triangle (L s) x a
      rw [distL] at a
      linarith [hs.1.1,ht.1.2,abs_le.mpr hs.1]
    have add (u : ℝ) : L s+u • B 1=L (s+u) := by dsimp [L]; module
    have endEq : L s+(t-s) • B 1=L t := by rw [add]; ring_nf
    obtain ⟨_,_,_,upper⟩ := S.independent_gap_contact (yR hs.1) hs.2 (σ.injective.ne (by decide : (1:Fin 3)≠2))
      (W.distinct S (yR hs.1) hs.2 (by decide)) (A.unit 1) into (sub_pos.mpr st) bound
      (r:=0) (sub_pos.mpr (yR hs.1)) (fun u hu => by
        rw [add]; intro e
        exact Set.disjoint_left.mp gap (show s+u∈Ioo s t from ⟨by linarith [hu.1],by linarith [hu.2]⟩)
          ⟨⟨by linarith [hs.1.1,hu.1],by linarith [ht.1.2,hu.2]⟩,e⟩)
    have cap := upper _ (subset_convexHull ℝ _ (Or.inl rfl))
    rw [endEq] at cap
    change gapFlatSpace Ω (F (σ 2)) (L t) ≤ (P s).direction at cap
    rw [equation s hs,AffineSubspace.direction_mk'] at cap
    have d := cap (gapUnit_mem (S.flat_chord (yR ht.1) ht.2 (σ 2)).1)
    have nz : B.coord 2 (gapUnit (gapFlatSpace Ω (F (σ 2)) (L t))).val≠0 := by
      intro z
      apply den ht
      simp only [IndependentRulingFrame.facing,gapFacing]
      split <;> first | exact z | exact (B.coord 2).map_neg _ | simpa only [map_neg,z,neg_zero]
    change B.coord 0 _-θ s*B.coord 2 _=0 at d
    exact ((div_eq_iff nz).mpr (sub_eq_zero.mp d)).symm
  let τ := ((Equiv.swap (0:Fin 3) 1).trans (Equiv.swap 0 2)).trans σ
  have ids : τ 0=σ 1 ∧ τ 1=σ 2 ∧ τ 2=σ 0 := ⟨rfl,rfl,rfl⟩
  obtain ⟨z,zh,line,ez,diff⟩ := S.odd_ruling_varying_plane hx ex τ
    (by rw [ids.1,ids.2.1]; exact A.distinct S hx ex (by decide))
    (by rw [ids.1,ids.2.2]; exact A.distinct S hx ex (by decide)) rp
  rw [ids.1] at line
  rw [ids.1,ids.2.1] at diff
  have one := (S.flat_chord hx ex (σ 1)).1
  have gen : ℝ ∙ B 1=gapFlatSpace Ω (F (σ 1)) x := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem ..).mpr (A.flat 1)) (by rw [finrank_span_singleton (B.ne_zero 1),one])
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (gen.symm ▸ AffineSubspace.mem_mk'.mp line)
  have zEq : L s=z := by dsimp [L]; rw [hs]; change x+(z-x)=z; abel
  have start : (0:ℝ)∈K := ⟨⟨by linarith,rp.le⟩,by simpa [L] using ex⟩
  have stop : s∈K := ⟨abs_le.mp (by rw [← distL,zEq]; exact (mem_ball.mp zh).le),by change extremeOn Ω F (L s); rwa [zEq]⟩
  have different : θ s≠θ 0 := by
    intro eq
    have same : P s=P 0 := by rw [equation s stop,equation 0 start,eq]
    change gapTangentPlane Ω F (σ 1) (σ 2) (L s)=gapTangentPlane Ω F (σ 1) (σ 2) (L 0) at same
    rw [zEq,show L 0=x by simp [L]] at same
    exact diff same
  have out {s t : ℝ} (hs : s∈K) (ht : t∈K) (lt : θ s<θ t) :
      ∃ l u : ℝ, l<u ∧ ∀ q∈Ioo l u, ∃ t : ℝ, |t|<δ ∧ extremeOn Ω F (x+t • A.basis 1) ∧ rulingPageSlope A.basis (A.facing (x+t • A.basis 1) 2)=q := by
    refine ⟨_,_,lt,?_⟩
    intro q hq
    obtain ⟨v,hv,eq⟩ := gap_trace_interval ck cont (fun s hs t ht => prop hs ht) hs ht (Ioo_subset_Icc_self hq)
    exact ⟨v,(abs_le.mpr hv.1).trans_lt rδ,hv.2,(rulingPageSlope_facing B _ _).trans eq⟩
  exact (lt_or_gt_of_ne different).elim (out stop start) (out start stop)

end AFEquality.Parabolic

