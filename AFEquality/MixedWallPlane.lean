/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.MixedWallDirections
import AFEquality.MixedWallContact
import AFEquality.MixedWallConfinement

/-! The common contact of a mixed wall is a compact subset of the envelope
ball. The radius is uniform over both middle slopes, kink sizes and normals.
The only direction data at the origin are the two limiting ruling lines. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric
open scoped Topology RealInnerProductSpace

private theorem kink_annihilates {Ω : Set (Space 3)} {f : Space 3 → ℝ}
    {x n : Space 3} {p : Space 3 →L[ℝ] ℝ} {t : ℝ} (pos : 0 < t)
    (base : p ∈ subgradOn Ω f x) (plus : p+t • innerSL ℝ n ∈ subgradOn Ω f x) :
    ∀ d ∈ flatDirectionsOn Ω f x, ⟪n,d⟫=0 := by
  intro d hd
  have same := Separator.subgradients_agree_on_flat hd base plus
  change p d = p d + t*⟪n,d⟫ at same
  exact (mul_eq_zero.mp (show t*⟪n,d⟫=0 by linarith)).resolve_left pos.ne'

/-- At a common middle-slope contact with nearly vertical normal, the contact set lies in
a plane of small slope over the horizontal coordinates. -/
theorem graph_of_mixed_normal {Ω : Set (Space 3)} {f : Space 3 → ℝ} {p : Space 3 →L[ℝ] ℝ}
    {x n : Space 3} {θ k : ℝ} (pos : 0 < k) (unit : ‖n‖=1)
    (xc : x ∈ contactSet Ω f p) (neg : p-k • innerSL ℝ n ∈ subgradOn Ω f x)
    (plus : p+k • innerSL ℝ n ∈ subgradOn Ω f x)
    (small : θ ≤ 1/4) (first : |n 0| ≤ θ) (second : |n 1| ≤ θ) :
    ∃ a b : ℝ, |a| ≤ 2*θ ∧ |b| ≤ 2*θ ∧ ∀ y ∈ contactSet Ω f p,
      y 2-x 2=a*(y 0-x 0)+b*(y 1-x 1) := by
  have sq (i : Fin 3) (hi : |n i| ≤ θ) : n i^2 ≤ (1/4:ℝ)^2 :=
    sq_le_sq.mpr (by simpa using hi.trans small)
  have norm := EuclideanSpace.real_norm_sq_eq n
  rw [unit,Fin.sum_univ_three] at norm
  have up : 1/2 ≤ |n 2| := by
    by_contra! bad
    have hl := abs_lt.mp bad
    nlinarith only [norm,sq 0 first,sq 1 second,
      mul_pos (show 0 < 1/2+n 2 by linarith only [hl.1]) (show 0 < 1/2-n 2 by linarith only [hl.2])]
  have nz : n 2 ≠ 0 := abs_pos.mp (by linarith)
  have ratio (i : Fin 3) (hi : |n i| ≤ θ) : |-(n i)/n 2| ≤ 2*θ := by
    rw [abs_div,abs_neg,div_le_iff₀ (abs_pos.mpr nz)]
    nlinarith only [hi,mul_le_mul_of_nonneg_left up ((abs_nonneg _).trans hi)]
  refine ⟨-(n 0)/n 2,-(n 1)/n 2,ratio 0 first,ratio 1 second,?_⟩
  intro y yc
  have orth := kink_contact_kernel xc yc pos pos neg plus
  change ⟪n,y-x⟫=0 at orth
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,Fin.sum_univ_three] at orth
  simp only [PiLp.sub_apply] at orth
  field_simp [nz]
  linarith only [orth]

/-- Uniform confinement at the mixed-wall hypotheses. We work on
the whole slope contact in the original convexity domain. -/
theorem compact_mixed_contacts_near_piece {S Ω N : Set (Space 3)}
    (hs : IsCompact S) (op : IsOpen Ω) (inc : convexHull ℝ S ⊆ Ω)
    (base : (0 : Space 3) ∈ interior (convexHull ℝ S)) (apart : (0 : Space 3) ∉ S)
    (nopen : IsOpen N) (nbase : (0 : Space 3) ∈ N) (ninc : N ⊆ Ω)
    {u f : Space 3 → ℝ} (cu : ConvexOn ℝ Ω u) (cf : ConvexOn ℝ Ω f)
    (eu : EqOn u (boundaryEnvelope S u) (convexHull ℝ S))
    (ef : EqOn f (boundaryEnvelope S f) (convexHull ℝ S))
    (u0 : flatDirectionsOn Ω u 0 ⊆ (ℝ ∙ EuclideanSpace.single (1 : Fin 3) (1:ℝ) : Submodule ℝ _))
    (f0 : flatDirectionsOn Ω f 0 ⊆ (ℝ ∙ EuclideanSpace.single (0 : Fin 3) (1:ℝ) : Submodule ℝ _))
    (fa : affineOnDoubleRulings N f) (ff : doubleRulingFlats N f)
    (ua : affineOnDoubleRulings (swapHorizontal ⁻¹' N) (u ∘ swapHorizontal))
    (uf : doubleRulingFlats (swapHorizontal ⁻¹' N) (u ∘ swapHorizontal))
    {L J : ℝ} (hL : 0 < L) (length : L ≤ 2) (hJ : 0 < J)
    (patch : ∀ t ∈ Icc (-J) J, ∀ s ∈ Icc (-L) L,
      gridPoint s t ∈ N ∧ swapHorizontal (gridPoint s t) ∈ N) :
    ∃ rC > (0:ℝ), ∀ r, 0 < r → r ≤ rC → ∀ x ∈ parabolicBox r,
      ∀ (n : Space 3) (p q : Space 3 →L[ℝ] ℝ) (ku kf : ℝ),
      ‖n‖=1 → 0 < ku → 0 < kf →
      x ∈ contactSet Ω u p → x ∈ contactSet Ω f q →
      p+ku • innerSL ℝ n ∈ subgradOn Ω u x →
      q-kf • innerSL ℝ n ∈ subgradOn Ω f x → q+kf • innerSL ℝ n ∈ subgradOn Ω f x →
      IsCompact (contactSet Ω u p ∩ contactSet Ω f q) ∧ contactSet Ω u p ∩ contactSet Ω f q ⊆ N := by
  let θ := L/81920
  have tp : 0 < θ := by dsimp [θ]; positivity
  have nu := nearby_flat_normals hs op inc cu eu apart u0 tp
  have nf := nearby_flat_normals hs op inc cf ef apart f0 tp
  obtain ⟨δ,hd,small⟩ := parabolicBox_subset_nhds (nu.and nf)
  obtain ⟨d,dp,win⟩ := parabolicBox_subset_nhds (inter_mem (isOpen_interior.mem_nhds base) (nopen.mem_nhds nbase))
  let rC := min (min δ (d/4)) (min (J/4) (L/614400))
  refine ⟨rC,lt_min (lt_min hd (by positivity)) (lt_min (by positivity) (by positivity)),?_⟩
  intro r hr cap x xb n p q ku kf nn hu hf xu xf pu mq pq
  have sd := (le_min_iff.mp (le_min_iff.mp cap).1)
  have sc := (le_min_iff.mp (le_min_iff.mp cap).2)
  have r4 : 4*r ≤ d := by linarith [sd.2]
  have w := win (4*r) (by positivity) r4
  have xb4 : x ∈ parabolicBox (4*r) :=
    ⟨by linarith [xb.1],by linarith [xb.2.1],by nlinarith [xb.2.2,sq_nonneg r]⟩
  have xh := interior_subset (w xb4).1
  have near := small r hr sd.1 xb
  have b₀ := near.2 xh n nn (kink_annihilates hf xf.2 pq)
  have b₁ := near.1 xh n nn (kink_annihilates hu xu.2 pu)
  simp only [EuclideanSpace.inner_single_right,conj_trivial,mul_one,one_mul] at b₀ b₁
  obtain ⟨a,b,ab,bb,graph⟩ := graph_of_mixed_normal hf nn xf mq pq (by dsimp [θ]; linarith)
    b₀.le b₁.le
  have slope : |a|+|b| ≤ L/20480 := by dsimp [θ] at ab bb; linarith
  have confined := mixed_contact_confined cu cf ninc fa ff ua uf hr hL sc.2 slope
    (fun t ht => patch t ⟨by linarith [ht.1,sc.1],by linarith [ht.2,sc.1]⟩) xb xu xf
    (fun y hy => graph y hy.2)
  obtain ⟨_,sr,vert,thin⟩ := mixedWallRadius_bounds hr hL sc.2 slope
  let ε := 96*(4*r)^2/L
  have ep : 0 ≤ ε := by dsimp [ε]; positivity
  have er : ε ≤ mixedWallRadius r a b := by change 400*ε ≤ _ at thin; linarith
  have whole {y} (yc : y ∈ contactSet Ω u p ∩ contactSet Ω f q) : y ∈ parabolicBox (4*r) := by
    obtain ⟨lo,hi,up⟩ := confined y yc
    have shift (i : Fin 3) : |y i| ≤ |y i-x i|+|x i| := by
      simpa only [sub_add_cancel] using abs_add_le (y i-x i) (x i)
    have ez := (mul_le_mul_of_nonneg_left er (add_nonneg (abs_nonneg a) (abs_nonneg b))).trans vert
    exact ⟨by linarith [shift 0,xb.1,lo.trans (er.trans sr)],
      by linarith [shift 1,xb.2.1,hi.trans (er.trans sr)],
      by nlinarith only [shift 2,xb.2.2,up.trans ez]⟩
  have H := compact_convexHull hs
  have cp := (compact_clipped_contact op H inc cu p).inter_right (compact_clipped_contact op H inc cf q).isClosed
  have eq : (convexHull ℝ S ∩ contactSet Ω u p) ∩ (convexHull ℝ S ∩ contactSet Ω f q) =
      contactSet Ω u p ∩ contactSet Ω f q := by
    ext y
    exact ⟨fun h => ⟨h.1.2,h.2.2⟩,fun h => let hy := interior_subset (w (whole h)).1;
      ⟨⟨hy,h.1⟩,⟨hy,h.2⟩⟩⟩
  exact ⟨eq ▸ cp,fun _ hy => (w (whole hy)).2⟩

end AFEquality.Parabolic
