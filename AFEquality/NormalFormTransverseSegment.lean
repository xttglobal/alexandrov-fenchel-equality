/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NormalFormExtremeRectangle
import AFEquality.RuledStripSections

/-! The transverse graph. A transverse segment in a compact embedded
parameter rectangle is a continuous section on a nondegenerate interval. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Set Metric Filter Cubical Module Parabolic
open scoped Topology Affine

/-- In a compact embedded parameter rectangle, a straight segment whose line
is transverse to the fibres meets the fibres over a closed interval in a
continuous graph. The graph uses the original parameter coordinates. -/
theorem closed_graph_of_segment {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (stem dir : ℝ → Space 3) (s t : X → ℝ) (cs : Continuous s) (ct : Continuous t)
    {U V : Set ℝ} (sU : ∀ x, s x∈U) (tV : ∀ x, t x∈V)
    (b : X → Space 3) (embed : Topology.IsEmbedding b) (repr : ∀ x, b x=stem (s x)+t x • dir (s x))
    {p q : Space 3} (ne : p≠q) (sub : segment ℝ p q ⊆ range b)
    (cross : ∀ x, b x∈segment ℝ p q → dir (s x)∉ℝ ∙ (q-p)) :
    ∃ l r : ℝ, l<r ∧ Icc l r ⊆ U ∧ ∃ η : ℝ → ℝ, ContinuousOn η (Icc l r) ∧
      MapsTo η (Icc l r) V ∧ (fun a => stem a+η a • dir a) '' Icc l r=segment ℝ p q := by
  classical
  let J := Icc (0:ℝ) 1
  let z (u : J) := p+u.val • (q-p)
  have cz : Continuous z := continuous_const.add (continuous_subtype_val.smul continuous_const)
  have mem (u : J) : z u∈segment ℝ p q := by rw [segment_eq_image']; exact ⟨_,u.property,rfl⟩
  let w (u : J) := embed.toHomeomorph.symm ⟨z u,sub (mem u)⟩
  have cw : Continuous w := embed.toHomeomorph.symm.continuous.comp (cz.subtype_mk _)
  have zw (u : J) : b (w u)=z u := congrArg Subtype.val (embed.toHomeomorph.apply_symm_apply _)
  let f := s ∘ w
  have cf : Continuous f := cs.comp cw
  have dn : q-p≠0 := sub_ne_zero.mpr ne.symm
  have inj : Function.Injective f := by
    intro u v eq
    change s (w u)=s (w v) at eq
    have delta : (t (w u)-t (w v)) • dir (s (w v))=(u.val-v.val) • (q-p) := by
      have diff := congrArg₂ (·-·) (repr (w u)) (repr (w v))
      rw [zw,zw,eq] at diff
      simpa only [z,add_sub_add_left_eq_sub,sub_smul] using diff.symm
    by_cases times : t (w u)=t (w v)
    · rw [times,sub_self,zero_smul] at delta
      apply Subtype.ext
      exact sub_eq_zero.mp ((smul_eq_zero.mp delta.symm).resolve_right dn)
    · have hit : (t (w u)-t (w v)) • dir (s (w v))∈ℝ ∙ (q-p) := by
        rw [delta]; exact (ℝ ∙ (q-p)).smul_mem _ (Submodule.mem_span_singleton_self _)
      exact False.elim (cross _ ((zw v).symm ▸ mem v)
        (((ℝ ∙ (q-p)).smul_mem_iff (sub_ne_zero.mpr times)).mp hit))
  let H := (cf.isClosedEmbedding inj).isEmbedding.toHomeomorph
  let l := sInf (range f)
  let r := sSup (range f)
  have compact : IsCompact (range f) := isCompact_range cf
  have conn : IsConnected (range f) := isConnected_range cf
  have interval : range f=Icc l r := eq_Icc_of_connected_compact conn compact
  let u : J := ⟨0,by constructor <;> norm_num⟩
  let v : J := ⟨1,by constructor <;> norm_num⟩
  have fu : f u∈Icc l r := interval ▸ mem_range_self u
  have fv : f v∈Icc l r := interval ▸ mem_range_self v
  have lr : l<r := lt_of_le_of_ne (fu.1.trans fu.2) (by
    intro same
    have e : f u=f v := by linarith [fu.1,fu.2,fv.1,fv.2]
    exact zero_ne_one (congrArg Subtype.val (inj e)))
  have within : Icc l r ⊆ range f := interval.ge
  let η (a : ℝ) := if h : a∈range f then t (w (H.symm ⟨a,h⟩)) else 0
  have atRange {a} (ha : a∈range f) : η a=t (w (H.symm ⟨a,ha⟩)) := dif_pos ha
  have hη : ContinuousOn η (range f) := by
    apply continuousOn_iff_continuous_restrict.mpr
    exact ((ct.comp cw).comp H.symm.continuous).congr (fun a => (atRange a.property).symm)
  have select {a} (ha : a∈Icc l r) : f (H.symm ⟨a,within ha⟩)=a :=
    congrArg Subtype.val (H.apply_symm_apply ⟨a,within ha⟩)
  have recover {a} (ha : a∈Icc l r) :
      stem a+η a • dir a=z (H.symm ⟨a,within ha⟩) := by
    let i := H.symm ⟨a,within ha⟩
    have si : s (w i)=a := select ha
    have pos := (repr (w i)).symm.trans (zw i)
    rw [si] at pos
    rw [atRange (within ha)]; exact pos
  refine ⟨l,r,lr,fun a ha => (select ha) ▸ sU _,η,hη.mono within,
    fun a ha => atRange (within ha) ▸ tV _,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨a,ha,rfl⟩
    change stem a+η a • dir a∈segment ℝ p q
    rw [recover ha]; exact mem _
  · intro x hx
    rw [segment_eq_image'] at hx
    obtain ⟨k,hk,rfl⟩ := hx
    let i : J := ⟨k,hk⟩
    have hi : f i∈Icc l r := interval ▸ mem_range_self i
    refine ⟨f i,hi,?_⟩
    change stem (f i)+η (f i) • dir (f i)=z i
    rw [recover hi]
    exact congrArg z (H.symm_apply_apply i)

/-- The graph on the open interval, in the form used to select two ordered
transversals in the incidence argument. -/
theorem transverse_graph_of_segment {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (stem dir : ℝ → Space 3) (s t : X → ℝ) (cs : Continuous s) (ct : Continuous t)
    {U V : Set ℝ} (sU : ∀ x, s x∈U) (tV : ∀ x, t x∈V)
    (b : X → Space 3) (embed : Topology.IsEmbedding b) (repr : ∀ x, b x=stem (s x)+t x • dir (s x))
    {p q : Space 3} (ne : p≠q) (sub : segment ℝ p q ⊆ range b)
    (cross : ∀ x, b x∈segment ℝ p q → dir (s x)∉ℝ ∙ (q-p)) :
    Nonempty (TransverseGraph stem dir U V) := by
  obtain ⟨l,r,lr,su,η,cη,ev,all⟩ := closed_graph_of_segment stem dir s t cs ct sU tV b embed repr ne sub cross
  refine ⟨⟨l,r,lr,Ioo_subset_Icc_self.trans su,η,cη.mono Ioo_subset_Icc_self,
    fun a ha => ev (Ioo_subset_Icc_self ha),p,q-p,sub_ne_zero.mpr ne.symm,?_⟩⟩
  intro a ha
  have hit : stem a+η a • dir a∈segment ℝ p q := all ▸ mem_image_of_mem _ (Ioo_subset_Icc_self ha)
  rw [segment_eq_image'] at hit
  obtain ⟨k,_,hk⟩ := hit
  exact ⟨k,hk.symm⟩

end AFEquality.RuledQuadric
