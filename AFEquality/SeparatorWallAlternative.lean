/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.CommonFlatNull
import AFEquality.WallSlopes
import AFEquality.CubeContactValues

/-! The exceptional separator values and the two kink
intervals at a remaining common flat. -/

noncomputable section
namespace AFEquality.Separator
open Set MeasureTheory Module Cubical
local notation "X" => Fin 3 → ℝ
local notation "V" => (Fin 3 → ℝ) →L[ℝ] ℝ

private theorem pair_sum {I : Finset (Fin 3)} (card : I.card=2) (F : Fin 3 → X → ℝ) :
    ∃ o : Fin 3, I = {o}ᶜ ∧ (∑ i ∈ I, F i) = ∑ j : Fin 2, F (o.succAbove j) := by
  have one : Iᶜ.card=1 := by rw [Finset.card_compl,Fintype.card_fin,card]
  obtain ⟨o,e⟩ := Finset.card_eq_one.mp one
  have eq := congrArg (fun s : Finset (Fin 3) => sᶜ) e
  simp only [compl_compl] at eq
  refine ⟨o,eq,?_⟩
  rw [eq,← Fin.image_succAbove_univ o,Finset.sum_image (fun i _ j _ h => o.succAbove_right_injective h)]

private theorem null_coordinate_planes (A : Fin 3 → Set ℝ) (small : ∀ i, (A i).Countable) :
    volume {c : Fin 3 → ℝ | ∃ i, c i ∈ A i} = 0 := by
  have e : {c : Fin 3 → ℝ | ∃ i, c i ∈ A i} = ⋃ i, (fun c : Fin 3 → ℝ => c i) ⁻¹' A i := by
    ext c; simp
  rw [e]
  apply measure_iUnion_null
  intro i
  have hz : volume (A i ×ˢ (univ : Set (Fin 2 → ℝ))) = 0 := by
    rw [Measure.volume_eq_prod,Measure.prod_prod,(small i).measure_zero volume,zero_mul]
  apply measure_mono_null _ ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).quasiMeasurePreserving.preimage_null hz)
  exact fun _ h => ⟨h,trivial⟩

/-- Almost every separator value inside the open value cube is attained.
At each extreme point of the convex hull of that level, either all rank
conditions hold, or two distinct entries have nondegenerate parallel
subgradient segments and the third has no line germ in their common plane. -/
theorem fixed_cube_wall_alternative {Ω : Set X} (ho : IsOpen Ω) (hin : cube (Fin 3) ⊆ Ω)
    (F : Fin 3 → X → ℝ) (hf : ∀ i, ConvexOn ℝ Ω (F i))
    (ξ : Fin 3 → C(V,ℝ)) (lip : ∀ i, LocallyLipschitz (ξ i))
    (lo : ∀ i x, x ∈ cube (Fin 3) → x i = -1 → ∀ p ∈ subgradOn Ω (F i) x, ξ i p = 0)
    (hi : ∀ i x, x ∈ cube (Fin 3) → x i = 1 → ∀ p ∈ subgradOn Ω (F i) x, ξ i p = 1) :
    ∃ Z : Set X, volume Z = 0 ∧
      ∀ c ∉ Z, (∀ i, c i ∈ Ioo (0:ℝ) 1) →
        let Y := level (fun i => subgradGraph Ω (F i)) (fun i => ξ i) c
        let T (I : Finset (Fin 3)) (x : X) := flatDirectionsOn Ω (∑ i ∈ I, F i) x
        ((convexHull ℝ Y).extremePoints ℝ).Nonempty ∧ (convexHull ℝ Y).extremePoints ℝ ⊆ Y ∧
        ∀ x ∈ (convexHull ℝ Y).extremePoints ℝ,
          (∀ I : Finset (Fin 3), I.Nonempty → finrank ℝ (Submodule.span ℝ (T I x)) + I.card ≤ 3) ∨
          ∃ (o : Fin 3) (N : V), N ≠ 0 ∧ N.toLinearMap.ker = Submodule.span ℝ (T {o}ᶜ x) ∧
            (∀ d ∈ T {o}ᶜ x, d ∈ flatDirectionsOn Ω (F o) x → d=0) ∧
            ∀ j : Fin 2, ∃ p : V, ∃ h : ℝ, 0 < h ∧ subgradOn Ω (F (o.succAbove j)) x =
              (fun t : ℝ => p+t • N) '' Icc 0 h := by
  classical
  let A (i : Fin 3) := (ξ i) '' openCellSlopes Ω (F i)
  have count (i : Fin 3) : (A i).Countable := (countable_openCellSlopes Ω (F i)).image (ξ i)
  have values := fixed_cube_contact_values ho hin F hf ξ lo hi
  let B (o : Fin 3) := {c : X | ∃ x ∈ cube (Fin 3),
    finrank ℝ (Submodule.span ℝ (flatDirectionsOn Ω (∑ j : Fin 2, F (o.succAbove j)) x)) = 2 ∧
    ((subgradOn Ω (F (o.succAbove 0)) x).Subsingleton ∨ (subgradOn Ω (F (o.succAbove 1)) x).Subsingleton) ∧
    ∀ i, c i ∈ ξ i '' subgradOn Ω (F i) x}
  have dim : finrank ℝ X = 3 := by simp
  have null (o) : volume (B o) = 0 := common_flat_values_null dim ho hin F hf (fun i => ξ i) lip o
  refine ⟨({c : X | ∃ i, c i ∈ A i} ∪ ⋃ o, B o),
    measure_union_null (null_coordinate_planes A count) (measure_iUnion_null null),?_⟩
  intro c good inCube Y T
  obtain ⟨_,_,_,near,sub,alt⟩ := values c inCube
  refine ⟨near,sub,?_⟩
  intro x hx
  have lev := sub hx
  rcases alt (fun i hi => good (Or.inl ⟨i,hi⟩)) x hx with ext | ⟨I,card,rank,fine⟩
  · exact Or.inl ext
  obtain ⟨o,eq,sum⟩ := pair_sum card F
  let W := Submodule.span ℝ (T I x)
  have rank' : finrank ℝ W+1=finrank ℝ X := by rw [dim]; change finrank ℝ (Submodule.span ℝ (T I x))+1=3; rw [rank]
  obtain ⟨N,ne,ker⟩ := exists_normal_of_codim_one W rank'
  have ne' : N.toLinearMap ≠ 0 := fun e => ne (ContinuousLinearMap.coe_injective e)
  obtain ⟨v,hv⟩ := LinearMap.surjective ne' (1:ℝ)
  have normal (j : Fin 2) (d : X) (hd : N d=0) : d ∈ flatDirectionsOn Ω (F (o.succAbove j)) x := by
    have h : d ∈ W := ker ▸ hd
    have cv : ConvexOn ℝ Ω (∑ i ∈ I, F i) := by rw [sum,Fin.sum_univ_two]; exact (hf _).add (hf _)
    obtain ⟨p,hp⟩ := subgradOn_nonempty ho cv (hin lev.1)
    change d ∈ Submodule.span ℝ (flatDirectionsOn Ω (∑ i ∈ I, F i) x) at h
    have dir : d ∈ flatDirectionsOn Ω (∑ i ∈ I, F i) x := by
      rw [flatDirectionsOn_eq_lineGerms cv (hin lev.1) hp,Submodule.span_eq] at h
      rwa [flatDirectionsOn_eq_lineGerms cv (hin lev.1) hp]
    apply (flatDirectionsOn_sum ho cv.1 (hin lev.1) F hf I d).mp dir
    simp [eq]
  have nk : ¬ ((subgradOn Ω (F (o.succAbove 0)) x).Subsingleton ∨
      (subgradOn Ω (F (o.succAbove 1)) x).Subsingleton) := by
    intro kink
    apply good (Or.inr (mem_iUnion_of_mem o ?_))
    refine ⟨x,lev.1,?_,kink,?_⟩
    · rwa [← sum]
    · intro i
      obtain ⟨p,hp,pc⟩ := lev.2 i
      exact ⟨p,hp.2,pc⟩
  have ns (j : Fin 2) : ¬(subgradOn Ω (F (o.succAbove j)) x).Subsingleton := by
    fin_cases j
    · exact fun h => nk (Or.inl h)
    · exact fun h => nk (Or.inr h)
  have wall (j : Fin 2) := kink_subgradient_segment ho (hf (o.succAbove j)) (hin lev.1)
    N v hv (normal j) (ns j)
  refine Or.inr ⟨o,N,ne,eq ▸ ker,?_,wall⟩
  rw [← eq]
  exact fine o (by simp [eq])

theorem cube_separator_wall_alternative {Ω : Set X} (ho : IsOpen Ω) (hin : cube (Fin 3) ⊆ Ω)
    (F : Fin 3 → X → ℝ) (hf : ∀ i, ConvexOn ℝ Ω (F i))
    (no : ∀ i x, x ∈ cube (Fin 3) → x i = -1 → ∀ y, y ∈ cube (Fin 3) → y i = 1 →
      Disjoint (subgradOn Ω (F i) x) (subgradOn Ω (F i) y)) :
    ∃ ξ : Fin 3 → C(V,ℝ), ∃ Z : Set X, volume Z = 0 ∧ (∀ i, LocallyLipschitz (ξ i)) ∧
      ∀ c ∉ Z, (∀ i, c i ∈ Ioo (0:ℝ) 1) →
        let Y := level (fun i => subgradGraph Ω (F i)) (fun i => ξ i) c
        let T (I : Finset (Fin 3)) (x : X) := flatDirectionsOn Ω (∑ i ∈ I, F i) x
        ((convexHull ℝ Y).extremePoints ℝ).Nonempty ∧ (convexHull ℝ Y).extremePoints ℝ ⊆ Y ∧
        ∀ x ∈ (convexHull ℝ Y).extremePoints ℝ,
          (∀ I : Finset (Fin 3), I.Nonempty → finrank ℝ (Submodule.span ℝ (T I x)) + I.card ≤ 3) ∨
          ∃ (o : Fin 3) (N : V), N ≠ 0 ∧ N.toLinearMap.ker = Submodule.span ℝ (T {o}ᶜ x) ∧
            (∀ d ∈ T {o}ᶜ x, d ∈ flatDirectionsOn Ω (F o) x → d=0) ∧
            ∀ j : Fin 2, ∃ p : V, ∃ h : ℝ, 0 < h ∧ subgradOn Ω (F (o.succAbove j)) x =
              (fun t : ℝ => p+t • N) '' Icc 0 h := by
  let face (i : Fin 3) (s : ℝ) := cube (Fin 3) ∩ (fun x : X => x i) ⁻¹' {s}
  have hc (i s) : IsCompact (face i s) := isCompact_Icc.inter_right (isClosed_singleton.preimage (continuous_apply i))
  choose ξ lip low high _ using fun i => exists_facet_separator ho (hf i) (hc i (-1)) (hc i 1)
    (inter_subset_left.trans hin) (inter_subset_left.trans hin)
    (fun x hx y hy => no i x hx.1 hx.2 y hy.1 hy.2)
  obtain ⟨Z,zero,good⟩ := fixed_cube_wall_alternative ho hin F hf ξ lip
    (fun i x hx he p hp => low i x ⟨hx,he⟩ p hp) (fun i x hx he p hp => high i x ⟨hx,he⟩ p hp)
  exact ⟨ξ,Z,zero,lip,good⟩

end AFEquality.Separator
