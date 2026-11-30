/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.OpenCellSlopes

/-! Compact ordered families of slopes. A strict probe gap at one fiber
separates all earlier fibers from all later ones. Opposite compact facets
can meet the same fiber at only finitely many parameters. -/

noncomputable section
namespace AFEquality.Parabolic
open Set

variable {V : Type*} [MetricSpace V]

/-- A globally Lipschitz separator with its two prescribed facet values. -/
structure FacetSeparator (A B : Set V) where
  toFun : C(V,ℝ)
  lipschitz : ∃ K, LipschitzWith K toFun
  lower : EqOn toFun 0 A
  upper : EqOn toFun 1 B
  unit : ∀ p, toFun p ∈ Icc (0:ℝ) 1

theorem exists_facetSeparator {A B : Set V} (a : IsCompact A) (b : IsCompact B)
    (h : Disjoint A B) : Nonempty (FacetSeparator A B) := by
  obtain ⟨ξ,K,lip,lo,hi,rng⟩ := Separator.globally_lipschitz_separator_of_compact a.isClosed b h
  exact ⟨⟨ξ,⟨K,lip⟩,lo,hi,rng⟩⟩

def slopeFamilyGraph (J : Set ℝ) (S : ℝ → Set V) := {z : ℝ × V | z.1 ∈ J ∧ z.2 ∈ S z.1}

/-- The two probes need only distinguish slopes on each individual fiber. -/
structure ProbedSlopes (J : Set ℝ) (S : ℝ → Set V) where
  compact : IsCompact (slopeFamilyGraph J S)
  read : Fin 2 → C(V,ℝ)
  ordered : ∀ i ⦃t u⦄, t ∈ J → u ∈ J → t < u → ∀ p ∈ S t, ∀ q ∈ S u, read i p ≤ read i q
  faithful : ∀ ⦃t⦄, t ∈ J → ∀ p ∈ S t, ∀ q ∈ S t, (∀ i, read i p = read i q) → p = q

theorem exists_separator_on_unions {A B P Q : Set V} (hA : IsCompact A) (hB : IsCompact B)
    (hP : IsCompact P) (hQ : IsCompact Q) (ab : Disjoint A B) (aq : Disjoint A Q)
    (pb : Disjoint P B) (pq : Disjoint P Q) :
    ∃ ξ : FacetSeparator A B, EqOn ξ.toFun 0 P ∧ EqOn ξ.toFun 1 Q := by
  obtain ⟨ξ⟩ := exists_facetSeparator (hA.union hP) (hB.union hQ)
    (disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨ab,aq⟩,disjoint_union_right.mpr ⟨pb,pq⟩⟩)
  exact ⟨⟨ξ.toFun,ξ.lipschitz,ξ.lower.mono subset_union_left,ξ.upper.mono subset_union_left,ξ.unit⟩,
    ξ.lower.mono subset_union_right,ξ.upper.mono subset_union_right⟩

/-- Every closed relation on pairs of slopes which misses the diagonal
occurs inside only finitely many fibers. A finite cover by open probe
straddles suffices since each straddle belongs to at most one parameter. -/
theorem ProbedSlopes.finite_separated_pairs {J : Set ℝ} {S : ℝ → Set V} (H : ProbedSlopes J S)
    {R : Set (V × V)} (closed : IsClosed R) (apart : ∀ p, (p,p) ∉ R) :
    {t ∈ J | ∃ p ∈ S t, ∃ q ∈ S t, (p,q) ∈ R}.Finite := by
  classical
  let G := slopeFamilyGraph J S
  let T := {w : (ℝ × V) × (ℝ × V) | w.1.1 = w.2.1 ∧ (w.1.2,w.2.2) ∈ R}
  have ht : IsClosed T := (isClosed_eq (continuous_fst.comp continuous_fst)
    (continuous_fst.comp continuous_snd)).inter (closed.preimage
      ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))
  let D := (G ×ˢ G) ∩ T
  have compact : IsCompact D := (H.compact.prod H.compact).inter_right ht
  let U (i : Fin 2 × ℝ) := {w : (ℝ × V) × (ℝ × V) |
    (H.read i.1 w.1.2 < i.2 ∧ i.2 < H.read i.1 w.2.2) ∨
    (H.read i.1 w.2.2 < i.2 ∧ i.2 < H.read i.1 w.1.2)}
  have op (i) : IsOpen (U i) := by
    have l := (H.read i.1).continuous.comp (continuous_snd.comp (continuous_fst (X := ℝ × V) (Y := ℝ × V)))
    have r := (H.read i.1).continuous.comp (continuous_snd.comp (continuous_snd (X := ℝ × V) (Y := ℝ × V)))
    exact ((isOpen_lt l continuous_const).inter (isOpen_lt continuous_const r)).union
      ((isOpen_lt r continuous_const).inter (isOpen_lt continuous_const l))
  have cov : D ⊆ ⋃ i, U i := by
    rintro ⟨⟨t,p⟩,⟨u,q⟩⟩ ⟨⟨⟨tj,ps⟩,⟨_,qs⟩⟩,e,pair⟩
    change t=u at e
    subst u
    have different : ¬ ∀ i, H.read i p = H.read i q := by
      intro h
      obtain rfl := H.faithful tj p ps q qs h
      exact apart p pair
    obtain ⟨i,hi⟩ := not_forall.mp different
    rcases lt_or_gt_of_ne hi with h | h
    · obtain ⟨c,hp,hq⟩ := exists_between h
      exact mem_iUnion.mpr ⟨(i,c),Or.inl ⟨hp,hq⟩⟩
    · obtain ⟨c,hq,hp⟩ := exists_between h
      exact mem_iUnion.mpr ⟨(i,c),Or.inr ⟨hq,hp⟩⟩
  obtain ⟨F,hF⟩ := compact.elim_finite_subcover U op cov
  let crosses (i : Fin 2 × ℝ) := {t ∈ J | (∃ p ∈ S t, H.read i.1 p < i.2) ∧
      ∃ q ∈ S t, i.2 < H.read i.1 q}
  have unique (i) : (crosses i).Subsingleton := by
    have no {t u} (ht : t ∈ crosses i) (hu : u ∈ crosses i) (lt : t<u) : False := by
      obtain ⟨p,hp,high⟩ := ht.2.2
      obtain ⟨q,hq,low⟩ := hu.2.1
      exact (H.ordered i.1 ht.1 hu.1 lt p hp q hq).not_gt (low.trans high)
    intro t ht u hu
    exact le_antisymm (le_of_not_gt (no hu ht)) (le_of_not_gt (no ht hu))
  apply (F.finite_toSet.biUnion (fun i _ => (unique i).finite)).subset
  rintro t ⟨tj,p,ps,q,qs,pair⟩
  have hd : ((t,p),(t,q)) ∈ D := ⟨⟨⟨tj,ps⟩,⟨tj,qs⟩⟩,rfl,pair⟩
  obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (hF hd)
  apply mem_iUnion₂.mpr
  rcases hu with ⟨l,r⟩ | ⟨l,r⟩
  · exact ⟨i,hi,tj,⟨p,ps,l⟩,q,qs,r⟩
  · exact ⟨i,hi,tj,⟨q,qs,l⟩,p,ps,r⟩

theorem ProbedSlopes.finite_wide_fibers {J : Set ℝ} {S : ℝ → Set V} (H : ProbedSlopes J S)
    {ε : ℝ} (he : 0 < ε) : {t ∈ J | ∃ p ∈ S t, ∃ q ∈ S t, ε ≤ dist p q}.Finite :=
  H.finite_separated_pairs (R := {z | ε ≤ dist z.1 z.2})
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
    (fun p hp => he.not_ge (by simpa using hp))

theorem ProbedSlopes.finite_two_facet_kinks {J : Set ℝ} {S : ℝ → Set V} (H : ProbedSlopes J S)
    {A B : Set V} (a : IsClosed A) (b : IsClosed B) (ab : Disjoint A B) :
    {t ∈ J | (S t ∩ A).Nonempty ∧ (S t ∩ B).Nonempty}.Finite := by
  apply (H.finite_separated_pairs (a.prod b) (fun _ h => disjoint_left.mp ab h.1 h.2)).subset
  rintro t ⟨tj,⟨p,ps,pa⟩,q,qs,qb⟩
  exact ⟨tj,p,ps,q,qs,pa,qb⟩

end AFEquality.Parabolic
