/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NormalFormTransverseSegment

/-! Choice of a transverse graph and a flat germ in every open parameter
rectangle of an embedded ruled surface. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Set Metric Filter Cubical Module Parabolic
open scoped Topology Affine

theorem ruling_germ_of_segment {Ω : Set (Space 3)} {f : Space 3 → ℝ} {p q : Space 3}
    {Y : Set (Space 3)} (ne : p≠q) (sub : segment ℝ p q ⊆ Y)
    (line : ∀ z∈segment ℝ p q, gapRuling Ω f z=line[ℝ,p,q]) :
    ∃ z∈Y, ∃ v : Sphere 3, v.val∈gapFlatSpace Ω f z ∧ ∀ᶠ u : ℝ in 𝓝 0, z+u • v.val∈Y := by
  let d := q-p
  let z := p+(1/2:ℝ) • d
  have nz : d≠0 := sub_ne_zero.mpr ne.symm
  let v := SubspaceProduct.unitDirection d nz
  have hz : z∈segment ℝ p q := by rw [segment_eq_image']; exact ⟨1/2,by constructor <;> norm_num,rfl⟩
  have eq := congrArg AffineSubspace.direction (line z hz)
  rw [gapRuling,AffineSubspace.direction_mk',direction_affineSpan,vectorSpan_pair_rev] at eq
  refine ⟨z,sub hz,v,?_,?_⟩
  · rw [eq]; exact (ℝ ∙ d).smul_mem _ (Submodule.mem_span_singleton_self _)
  · have cont : Continuous (fun u : ℝ => 1/2+u*‖d‖⁻¹) := by fun_prop
    have near := (cont.tendsto 0) (isOpen_Ioo.mem_nhds (show 1/2+(0:ℝ)*‖d‖⁻¹∈Ioo (0:ℝ) 1 by constructor <;> norm_num))
    filter_upwards [near] with u hu
    apply sub
    rw [segment_eq_image']
    refine ⟨_,Ioo_subset_Icc_self hu,?_⟩
    change p+(1/2+u*‖d‖⁻¹) • d=(p+(1/2:ℝ) • d)+u • (‖d‖⁻¹ • d)
    rw [add_smul,smul_smul,add_assoc]

private def intervalParameter (a b x : ℝ) := (a+b)/2+(b-a)/4*x

private theorem intervalParameter_within {a b x : ℝ} (ab : a<b) (h : x∈Icc (-1:ℝ) 1) :
    intervalParameter a b x∈Ioo a b := by
  dsimp [intervalParameter]
  constructor <;> nlinarith [h.1,h.2,mul_nonneg (sub_nonneg.mpr ab.le) (show 0≤x+1 by linarith [h.1]),
    mul_nonneg (sub_nonneg.mpr ab.le) (sub_nonneg.mpr h.2)]

/-- Transverse graph selection in the original open strip coordinates. The
same segment gives both a graph over a nondegenerate first interval and an
intrinsic flat germ whose small two-sided strokes stay inside the chosen
rectangle image. -/
theorem transverse_section_in_open_rectangle {Ω F a R} (S : GapNullBall Ω F a R)
    {U : Set (Space 3)} (op : IsOpen U) (inside : U⊆ball a R)
    (empty : interior ({z | extremeOn Ω F z}∩U)=∅)
    (j : Fin 3) (noGap : ∀ x∈U, extremeOn Ω F x → ∀ z∈U, z∈gapRuling Ω (F j) x → extremeOn Ω F z)
    (stem dir : ℝ → Space 3) {l r h k : ℝ} (lr : l<r) (hk : h<k) :
    let K := Ioo l r ×ˢ Ioo h k
    let B := fun x : ℝ × ℝ => stem x.1+x.2 • dir x.1
    ContinuousOn B K → InjOn B K → MapsTo B K ({z | extremeOn Ω F z}∩U) →
    (∀ x∈K, dir x.1∉gapFlatSpace Ω (F j) (B x)) →
    Nonempty (TransverseGraph stem dir (Ioo l r) (Ioo h k)) ∧
      ∃ z∈B '' K, ∃ v : Sphere 3, v.val∈gapFlatSpace Ω (F j) z ∧ ∀ᶠ u : ℝ in 𝓝 0, z+u • v.val∈B '' K := by
  intro K B cb ib insideB cross
  let P (x : Fin 2 → ℝ) := (intervalParameter l r (x 0),intervalParameter h k (x 1))
  have cP : Continuous P := by unfold P intervalParameter; fun_prop
  have mP : MapsTo P (cube (Fin 2)) K := fun _ hx => ⟨intervalParameter_within lr (mem_cube.mp hx 0),
    intervalParameter_within hk (mem_cube.mp hx 1)⟩
  have iP : Function.Injective P := by
    intro x y eq
    have ex := congrArg Prod.fst eq
    have ey := congrArg Prod.snd eq
    dsimp [P,intervalParameter] at ex ey
    ext i
    fin_cases i
    · exact (mul_left_cancel₀ (show (r-l)/4≠0 by positivity)) (add_left_cancel ex)
    · exact (mul_left_cancel₀ (show (k-h)/4≠0 by positivity)) (add_left_cancel ey)
  let b := B ∘ P
  have c : ContinuousOn b (cube (Fin 2)) := cb.comp cP.continuousOn mP
  have i : InjOn b (cube (Fin 2)) := fun _ hx _ hy e => iP (ib (mP hx) (mP hy) e)
  obtain ⟨p,q,ne,sub,line⟩ := segment_in_extreme_rectangle S op inside empty j noGap b c i (insideB.comp mP)
  have inRect : b '' cube (Fin 2) ⊆ B '' K := by rintro _ ⟨v,hv,rfl⟩; exact ⟨_,mP hv,rfl⟩
  refine ⟨?_,ruling_germ_of_segment ne (sub.trans inRect) line⟩
  let X := cube (Fin 2)
  have comp : IsCompact X := by
    rw [show X=cube (Fin 2) from rfl,cube,← pi_univ_Icc]; exact isCompact_univ_pi fun _ => isCompact_Icc
  letI : CompactSpace X := isCompact_iff_compactSpace.mp comp
  let g (x : X) := b x.val
  have cg : Continuous g := continuousOn_iff_continuous_restrict.mp c
  have embed := (cg.isClosedEmbedding (fun x y e => Subtype.ext (i x.property y.property e))).isEmbedding
  apply transverse_graph_of_segment stem dir (fun x : X => (P x.val).1) (fun x : X => (P x.val).2)
    (cP.fst.comp continuous_subtype_val) (cP.snd.comp continuous_subtype_val) (fun x => (mP x.property).1)
    (fun x => (mP x.property).2) g embed (fun _ => rfl) ne
  · intro z hz
    obtain ⟨x,hx,eq⟩ := sub hz
    exact ⟨⟨x,hx⟩,eq⟩
  · intro x hx mem
    apply cross _ (mP x.property)
    have eq := congrArg AffineSubspace.direction (line _ hx)
    rw [gapRuling,AffineSubspace.direction_mk',direction_affineSpan,vectorSpan_pair_rev] at eq
    exact eq.symm ▸ mem

end AFEquality.RuledQuadric
