/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledSeparatorChoiceCore

/-! Cutting the compact slope graph either at one kink or across an
interval of singleton fibers gives the two separator choices. -/

noncomputable section
namespace AFEquality.Parabolic
open Set
variable {V : Type*} [MetricSpace V] {J : Set ℝ} {S : ℝ → Set V} {A B : Set V} {m : ℝ}

/-- Separation hypotheses from distinct ruling contacts and the two lateral facets. -/
structure RuledFacetWindow (J : Set ℝ) (S : ℝ → Set V) (A B : Set V) (m : ℝ) : Prop where
  lowerCompact : IsCompact A
  upperCompact : IsCompact B
  opposite : Disjoint A B
  distinct : ∀ ⦃t u⦄, t ∈ J → u ∈ J → t ≠ u → Disjoint (S t) (S u)
  missesUpper : ∀ ⦃t⦄, t ∈ J → t ≤ m → Disjoint (S t) B
  missesLower : ∀ ⦃t⦄, t ∈ J → -m ≤ t → Disjoint A (S t)

private def cutSlopes (J : Set ℝ) (S : ℝ → Set V) (T : Set ℝ) (P : Set V) : Set V :=
  Prod.snd '' (slopeFamilyGraph J S ∩ (T ×ˢ P))

private theorem compact_cut (H : ProbedSlopes J S) {T : Set ℝ} {P : Set V}
    (ct : IsClosed T) (cp : IsClosed P) : IsCompact (cutSlopes J S T P) :=
  (H.compact.inter_right (ct.prod cp)).image continuous_snd

theorem ProbedSlopes.compact_fiber (H : ProbedSlopes J S) {t : ℝ} (tj : t ∈ J) :
    IsCompact (S t) := by
  have eq : cutSlopes J S {t} univ = S t := by
    ext p
    constructor
    · rintro ⟨⟨u,q⟩,⟨⟨_,hq⟩,ht,_⟩,rfl⟩
      obtain rfl : u = t := ht
      exact hq
    · exact fun h => ⟨(t,p),⟨⟨tj,h⟩,rfl,trivial⟩,rfl⟩
  exact eq ▸ compact_cut H isClosed_singleton isClosed_univ

private theorem interval_cut (H : ProbedSlopes J S) (W : RuledFacetWindow J S A B m)
    {l r : ℝ} (lm : l ≤ m) (rm : -m ≤ r) {P Q : Set V}
    (pClosed : IsClosed P) (qClosed : IsClosed Q) (gap : l < r ∨ Disjoint P Q) :
    ∃ ξ : FacetSeparator A B,
      (∀ t ∈ J, t ≤ l → ∀ p ∈ S t, p ∈ P → ξ.toFun p = 0) ∧
      (∀ t ∈ J, r ≤ t → ∀ p ∈ S t, p ∈ Q → ξ.toFun p = 1) := by
  let left := cutSlopes J S (Iic l) P
  let right := cutSlopes J S (Ici r) Q
  have aq : Disjoint A right := by
    apply disjoint_left.mpr
    rintro p pa ⟨⟨u,q⟩,⟨⟨uj,qs⟩,ru,_⟩,rfl⟩
    exact disjoint_left.mp (W.missesLower uj (rm.trans ru)) pa qs
  have pb : Disjoint left B := by
    apply disjoint_left.mpr
    rintro p ⟨⟨t,q⟩,⟨⟨tj,qs⟩,tl,_⟩,rfl⟩ qb
    exact disjoint_left.mp (W.missesUpper tj (le_trans tl lm)) qs qb
  have pq : Disjoint left right := by
    apply disjoint_left.mpr
    rintro p ⟨⟨t,x⟩,⟨⟨tj,xt⟩,tl,xp⟩,rfl⟩ ⟨⟨u,y⟩,⟨⟨uj,yu⟩,ru,yq⟩,e⟩
    change y=x at e
    subst y
    by_cases h : t=u
    · subst u
      rcases gap with g | g
      · exact (not_lt_of_ge (le_trans ru tl)) g
      · exact disjoint_left.mp g xp yq
    · exact disjoint_left.mp (W.distinct tj uj h) xt yu
  obtain ⟨ξ,h₀,h₁⟩ := exists_separator_on_unions W.lowerCompact W.upperCompact
    (compact_cut H isClosed_Iic pClosed) (compact_cut H isClosed_Ici qClosed) W.opposite aq pb pq
  exact ⟨ξ, fun t tj tl p ps pp => h₀ ⟨(t,p),⟨⟨tj,ps⟩,tl,pp⟩,rfl⟩,
    fun t tj rt p ps qp => h₁ ⟨(t,p),⟨⟨tj,ps⟩,rt,qp⟩,rfl⟩⟩

/-- At a kink the separator covers the full interval. It is
constant on every earlier and every later ruling. -/
theorem ProbedSlopes.separator_at_kink (H : ProbedSlopes J S) (W : RuledFacetWindow J S A B m)
    {t : ℝ} (tj : t ∈ J) (tm : t ∈ Icc (-m) m) (kink : ¬ (S t).Subsingleton)
    (conn : IsPreconnected (S t)) :
    ∃ ξ : FacetSeparator A B,
      (∀ u ∈ J, u < t → EqOn ξ.toFun 0 (S u)) ∧
      (∀ u ∈ J, t < u → EqOn ξ.toFun 1 (S u)) ∧ ξ.toFun '' S t = Icc 0 1 := by
  obtain ⟨p,hp,q,hq,ne⟩ := not_subsingleton_iff.mp kink
  obtain ⟨i,hi⟩ := not_forall.mp (fun h => ne (H.faithful tj p hp q hq h))
  have pair : ∃ a ∈ S t, ∃ b ∈ S t, H.read i a < H.read i b := by
    rcases lt_or_gt_of_ne hi with lt | gt
    · exact ⟨p,hp,q,hq,lt⟩
    · exact ⟨q,hq,p,hp,gt⟩
  obtain ⟨a,ha,b,hb,lt⟩ := pair
  let P := (H.read i) ⁻¹' Iic (H.read i a)
  let Q := (H.read i) ⁻¹' Ici (H.read i b)
  have gap : Disjoint P Q := disjoint_left.mpr fun _ l r => lt.not_ge (le_trans r l)
  obtain ⟨ξ,lo,hi'⟩ := interval_cut H W tm.2 tm.1
    (isClosed_Iic.preimage (H.read i).continuous) (isClosed_Ici.preimage (H.read i).continuous) (Or.inr gap)
  refine ⟨ξ,fun u uj ut x hx => lo u uj ut.le x hx (H.ordered i uj tj ut x hx a ha),
    fun u uj tu x hx => hi' u uj tu.le x hx (H.ordered i tj uj tu b hb x hx),?_⟩
  refine Subset.antisymm (image_subset_iff.mpr fun x _ => ξ.unit x) ?_
  intro y hy
  apply conn.intermediate_value ha hb ξ.toFun.continuous.continuousOn
  rwa [lo t tj le_rfl a ha (show H.read i a ≤ H.read i a from le_rfl), hi' t tj le_rfl b hb (show H.read i b ≤ H.read i b from le_rfl)]

omit [MetricSpace V] in
private theorem constant_image {f : V → ℝ} {T : Set V} {c : ℝ} (h : ∀ x ∈ T, f x = c) :
    (f '' T).Subsingleton := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  exact (h p hp).trans (h q hq).symm

/-- The alternatives of the separator choice. The exceptional parameter,
when present, belongs to the central interval. -/
theorem exists_ruled_separator_alternative (H : ProbedSlopes J S) (W : RuledFacetWindow J S A B m)
    (hm : 0 < m) (inside : Icc (-m) m ⊆ J) (conn : ∀ t ∈ J, IsPreconnected (S t))
    {G : ℝ → Set V} (HG : ProbedSlopes J G) {C D : Set V}
    (c : IsCompact C) (d : IsCompact D) (cd : Disjoint C D) :
    ∃ (ξ : FacetSeparator A B) (η : FacetSeparator C D),
      (∀ t ∈ J, (ξ.toFun '' S t).Subsingleton) ∨
      ∃ t ∈ Icc (-m) m, (∀ u ∈ J, u ≠ t → (ξ.toFun '' S u).Subsingleton) ∧
        (η.toFun '' G t).Subsingleton := by
  classical
  let bad := {t ∈ J | (G t ∩ C).Nonempty ∧ (G t ∩ D).Nonempty}
  have fin : bad.Finite := HG.finite_two_facet_kinks c.isClosed d.isClosed cd
  by_cases has : ∃ t ∈ Icc (-m) m, t ∉ bad ∧ ¬ (S t).Subsingleton
  · obtain ⟨t,tm,good,kink⟩ := has
    have tj := inside tm
    obtain ⟨ξ,lo,hi,_⟩ := H.separator_at_kink W tj tm kink (conn t tj)
    have choice : ∃ η : FacetSeparator C D, (η.toFun '' G t).Subsingleton := by
      have compact := HG.compact_fiber tj
      by_cases g : Disjoint (G t) D
      · obtain ⟨z⟩ := exists_facetSeparator (c.union compact) d (disjoint_union_left.mpr ⟨cd,g⟩)
        exact ⟨⟨z.toFun,z.lipschitz,z.lower.mono subset_union_left,z.upper,z.unit⟩,
          constant_image (fun _ hx => z.lower (Or.inr hx))⟩
      · have h : Disjoint C (G t) := disjoint_left.mpr (fun x xc xg =>
          good ⟨tj,⟨x,xg,xc⟩,not_disjoint_iff_nonempty_inter.mp g⟩)
        obtain ⟨z⟩ := exists_facetSeparator c (d.union compact) (disjoint_union_right.mpr ⟨cd,h⟩)
        exact ⟨⟨z.toFun,z.lipschitz,z.lower,z.upper.mono subset_union_left,z.unit⟩,
          constant_image (fun _ hx => z.upper (Or.inr hx))⟩
    obtain ⟨η,hη⟩ := choice
    refine ⟨ξ,η,Or.inr ⟨t,tm,?_,hη⟩⟩
    intro u uj ne
    rcases lt_or_gt_of_ne ne with h | h
    · exact constant_image (fun _ hx => lo u uj h hx)
    · exact constant_image (fun _ hx => hi u uj h hx)
  · obtain ⟨t,tm,tb⟩ := (Ioo_infinite (neg_lt_self hm)).exists_notMem_finite fin
    obtain ⟨l,r,⟨lt,tr⟩,free⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((isOpen_Ioo.inter fin.isClosed.isOpen_compl).mem_nhds ⟨tm,tb⟩)
    obtain ⟨l',ll',l't⟩ := exists_between lt
    obtain ⟨r',tr',r'r⟩ := exists_between tr
    have lm := (free ⟨ll',l't.trans tr⟩).1.2
    have rm := (free ⟨lt.trans tr',r'r⟩).1.1
    obtain ⟨ξ,low,high⟩ := interval_cut H W lm.le rm.le
      (isClosed_univ (X := V)) isClosed_univ (Or.inl (l't.trans tr'))
    obtain ⟨η⟩ := exists_facetSeparator c d cd
    refine ⟨ξ,η,Or.inl ?_⟩
    intro u uj
    rcases le_or_gt u l' with h | h
    · exact constant_image (fun p hp => low u uj h p hp trivial)
    rcases le_or_gt r' u with h' | h'
    · exact constant_image (fun p hp => high u uj h' p hp trivial)
    have good := free ⟨ll'.trans h,h'.trans r'r⟩
    have single : (S u).Subsingleton := by
      by_contra k
      exact has ⟨u,Ioo_subset_Icc_self good.1,good.2,k⟩
    exact single.image _

end AFEquality.Parabolic
