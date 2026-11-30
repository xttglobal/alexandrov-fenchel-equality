/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.WallLeaf
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Changing the origin and orthonormal coordinates of a leaf. -/

noncomputable section
namespace AFEquality.Extrusion.WallLeaf
open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology NNReal

variable {n : ℕ} (e : Space n ≃ᵃⁱ[ℝ] Space n)

private abbrev rotation := e.linearIsometryEquiv

/-- Subgradient covariance, including subtraction of an affine summand
when a translated quadratic is expressed in new coordinates. -/
theorem slope_frame {Ω : Set (Space n)} {f g : Space n → ℝ} {l : Space n} {c : ℝ}
    (eq : ∀ y ∈ e ⁻¹' Ω, f (e y) = g y + ⟪l,y⟫ + c) {x : Space n} (hx : e x ∈ Ω)
    (p : Space n) : innerSL ℝ (rotation e (p+l)) ∈ subgradOn Ω f (e x) ↔
      innerSL ℝ p ∈ subgradOn (e ⁻¹' Ω) g x := by
  have id (y : Space n) : ⟪rotation e (p+l),e y-e x⟫ = ⟪p,y-x⟫ + ⟪l,y⟫ - ⟪l,x⟫ := by
    rw [← show rotation e (y-x) = e y-e x from e.map_vsub y x,(rotation e).inner_map_map,inner_add_left,inner_sub_right l]
    ring
  constructor
  · intro h y hy
    have b := h (e y) hy
    change f (e x) + ⟪rotation e (p+l),e y-e x⟫ ≤ f (e y) at b
    rw [eq x hx,eq y hy,id] at b
    change g x+⟪p,y-x⟫ ≤ g y
    linarith only [b]
  · intro h z hz
    obtain ⟨y,rfl⟩ := e.surjective z
    have b := h y hz
    change g x+⟪p,y-x⟫ ≤ g y at b
    change f (e x) + ⟪rotation e (p+l),e y-e x⟫ ≤ f (e y)
    rw [eq x hx,eq y hz,id]
    linarith only [b]

private theorem diagonal_frame {Ω D : Set (Space n)} (inc : D ⊆ e ⁻¹' Ω) {f g : Space n → ℝ}
    {l : Space n} {c : ℝ} (eq : ∀ y ∈ e ⁻¹' Ω, f (e y) = g y + ⟪l,y⟫ + c) :
    mongeAmpereMass Ω (e '' D) f = mongeAmpereMass (e ⁻¹' Ω) D g := by
  let A := {p : Space n | innerSL ℝ p ∈ subgradientImage (e ⁻¹' Ω) D g}
  have im : {z : Space n | innerSL ℝ z ∈ subgradientImage Ω (e '' D) f} =
      rotation e '' ((fun p => p+l) '' A) := by
    ext z
    obtain ⟨q,rfl⟩ := (rotation e).surjective z
    let p := q-l
    have qp : q = p+l := (sub_add_cancel q l).symm
    rw [qp]
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,h⟩
      exact ⟨_,⟨p,⟨x,hx,(slope_frame e eq (inc hx) p).mp h⟩,rfl⟩,rfl⟩
    · rintro ⟨_,⟨r,⟨x,hx,hr⟩,rfl⟩,same⟩
      have same' : r = p := add_right_cancel ((rotation e).injective same)
      exact ⟨_,mem_image_of_mem _ hx,(slope_frame e eq (inc hx) p).mpr (same' ▸ hr)⟩
  let R := (rotation e).toMeasurableEquiv
  have pres : MeasurePreserving R volume volume := (rotation e).measurePreserving
  unfold mongeAmpereMass Measure.real
  rw [im]
  change (volume (R '' ((fun p => p+l) '' A))).toReal = (volume A).toReal
  rw [R.image_eq_preimage_symm,pres.symm.measure_preimage_equiv]
  simp [Set.image_add_right]

variable {m : ℕ} (W : MixedChartWindow (m+1)) (e : Space (m+1) ≃ᵃⁱ[ℝ] Space (m+1))

def frameWindow : MixedChartWindow (m+1) where
  domain := e ⁻¹' W.domain
  isOpen := W.isOpen.preimage e.continuous
  convex := W.convex.affine_preimage e.toAffineEquiv.toAffineMap
  region := e ⁻¹' W.region
  compact := e.toHomeomorph.isClosedEmbedding.isCompact_preimage W.compact
  nonempty := e.surjective.nonempty_preimage.mpr W.nonempty
  subset := preimage_mono W.subset

def frameEntry (f : W.Entry) : (frameWindow W e).Entry :=
  ⟨f.val ∘ e,f.property.comp_affineMap e.toAffineEquiv.toAffineMap⟩

/-- Covariance holds for the canonical measures, hence also on thin Borel
sets. The auxiliary affine functions account for arbitrary chart origins. -/
theorem mass_frame (i j : Fin (m+2)) (F : Fin (m+1) → W.Entry)
    (G : Fin (m+1) → (frameWindow W e).Entry) (l : Fin (m+1) → Space (m+1)) (c : Fin (m+1) → ℝ)
    (eq : ∀ b y, y ∈ e ⁻¹' W.domain → (F b).val (e y) = (G b).val y + ⟪l b,y⟫ + c b) :
    W.mass i F = ((frameWindow W e).mass j G).map e := by
  let V := frameWindow W e
  have onOpen (O : Set (Space (m+1))) (ho : IsOpen O) : W.mass i F O = (V.mass j G).map e O := by
    rw [Measure.map_apply e.continuous.measurable ho.measurableSet]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (W.mass i F).real O = (V.mass j G).real (e ⁻¹' O)
    rw [W.mass_open i F ho,V.mass_open j G (ho.preimage e.continuous)]
    let D := (e ⁻¹' O) ∩ interior V.region
    have de : O ∩ interior W.region = e '' D := by
      change _ = e.toHomeomorph '' ((e.toHomeomorph ⁻¹' O) ∩ interior (e.toHomeomorph ⁻¹' W.region))
      rw [← e.toHomeomorph.preimage_interior,← preimage_inter,e.toHomeomorph.surjective.image_preimage]
    rw [de]
    unfold mixedMongeAmpereMass
    congr 1
    apply Finset.sum_congr rfl
    intro I _
    congr 1
    apply diagonal_frame e (inter_subset_right.trans (interior_subset.trans V.subset)) (l:=∑ b ∈ I, l b) (c:=∑ b ∈ I, c b)
    intro y hy
    simp only [Finset.sum_apply,sum_inner,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => eq b y hy
  exact ext_of_generate_finite _ BorelSpace.measurable_eq isPiSystem_isOpen onOpen (onOpen univ isOpen_univ)


theorem tensor_frame (i j : Fin (m+2)) (B : Fin m → W.Entry) (v w : Space (m+1))
    {D : Set (Space (m+1))} (ms : MeasurableSet D) :
    W.mixedHessianTensor i B (e.linearIsometryEquiv v) (e.linearIsometryEquiv w) (e '' D) =
      (frameWindow W e).mixedHessianTensor j (frameEntry W e ∘ B) v w D := by
  let V := frameWindow W e
  let R := e.linearIsometryEquiv
  let T := W.mixedHessianTensor i B
  let S := V.mixedHessianTensor j (frameEntry W e ∘ B)
  have diag (a : Space (m+1)) : T (R a) (R a) (e '' D) = S a a D := by
    let s := ⟪e 0,R a⟫
    have rot (y : Space (m+1)) : ⟪e y,R a⟫ = ⟪y,a⟫+s := by
      have d : R y = e y - e 0 := by simpa using e.map_vsub y 0
      rw [← sub_eq_iff_eq_add,← inner_sub_left,← d,R.inner_map_map]
    have eq := mass_frame W e i j (Fin.cons (W.rankOneQuadratic (R a)) B)
      (Fin.cons (V.rankOneQuadratic a) (frameEntry W e ∘ B))
      (Fin.cons (s • a) (fun _ => 0)) (Fin.cons (s^2/2) (fun _ => 0))
      (fun b => Fin.cases (fun y _ => by
        change ⟪e y,R a⟫^2/2 = ⟪y,a⟫^2/2 + ⟪s • a,y⟫ + s^2/2
        rw [rot,real_inner_smul_left,real_inner_comm a y]; ring)
        (fun b y _ => by simp [frameEntry]) b)
    have img : MeasurableSet (e '' D) := e.toHomeomorph.measurableEmbedding.measurableSet_image.mpr ms
    simp only [T,S,MixedChartWindow.mixedHessianTensor_diagonal,
      Measure.toSignedMeasure_apply_measurable img,Measure.toSignedMeasure_apply_measurable ms,
      eq,Measure.real,Measure.map_apply e.continuous.measurable img,e.injective.preimage_image]
    rfl
  have both := diag (v+w)
  have tsym : T (R w) (R v) = T (R v) (R w) := W.mixedHessianTensor_symm i B _ _
  have ssym : S w v = S v w := V.mixedHessianTensor_symm j _ _ _
  simp only [map_add,LinearMap.add_apply,_root_.add_apply,tsym,ssym] at both
  change T (R v) (R w) _ = S v w _
  linarith only [both,diag v,diag w]

/-- The one-leaf formula in a translated and rotated chart.
The left tensor and the kink hypothesis use the original functions. -/
theorem one_leaf_affine_frame (W : MixedChartWindow 3) (e : Space 3 ≃ᵃⁱ[ℝ] Space 3)
    (i : Fin 4) (g u : W.Entry) (q : Space 3) (k : ℝ≥0)
    (V : MixedChartWindow 2) (U : V.Entry)
    (window : plane '' V.region ⊆ e ⁻¹' W.region)
    (slice : EqOn ((u.val ∘ e) ∘ plane) U.val V.region) {D : Set (Space 2)}
    (ms : MeasurableSet D) (inc : D ⊆ interior V.region)
    (inside : e '' (plane '' D) ⊆ interior W.region)
    (kink : ∀ x ∈ D, {p | innerSL ℝ p ∈ subgradOn W.domain g.val (e (plane x))} =
      (fun t : ℝ => q + t • e.linearIsometryEquiv normal) '' Icc 0 (k:ℝ))
    (v w : Space 3) :
    W.mixedHessianTensor i (Fin.cons g (fun _ => u)) v w (e '' (plane '' D)) =
      ((k:ℝ)/3) * V.mixedHessianTensor 0 (fun _ => U) (projection (e.linearIsometryEquiv.symm v))
        (projection (e.linearIsometryEquiv.symm w)) D := by
  let R := e.linearIsometryEquiv
  have intW : plane '' D ⊆ interior (frameWindow W e).region := by
    change _ ⊆ interior (e.toHomeomorph ⁻¹' W.region)
    rw [← e.toHomeomorph.preimage_interior]
    exact image_subset_iff.mp inside
  have kin (x) (hx : x ∈ D) : {p | innerSL ℝ p ∈ subgradOn (frameWindow W e).domain (frameEntry W e g).val (plane x)} =
      (fun t : ℝ => R.symm q + t • normal) '' Icc 0 (k:ℝ) := by
    have point := W.subset (interior_subset (inside (mem_image_of_mem _ (mem_image_of_mem _ hx))))
    have fiber (p) := slope_frame e (f:=g.val) (g:=g.val ∘ e) (l:=0) (c:=0) (fun _ _ => by simp) point p
    simp only [add_zero] at fiber
    ext p
    change innerSL ℝ p ∈ subgradOn (e ⁻¹' W.domain) (g.val ∘ e) (plane x) ↔ _
    rw [← fiber]
    change R p ∈ {a | innerSL ℝ a ∈ subgradOn W.domain g.val (e (plane x))} ↔ _
    rw [kink x hx]
    constructor
    · rintro ⟨t,ht,eq⟩
      refine ⟨t,ht,R.injective ?_⟩
      simpa [R] using eq
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,ht,by simp [R]⟩
  have first := tensor_frame W e i 0 (Fin.cons g (fun _ => u)) (R.symm v) (R.symm w)
    (plane_embedding.measurableEmbedding.measurableSet_image.mpr ms)
  simp only [R,LinearIsometryEquiv.apply_symm_apply] at first
  refine first.trans ?_
  have tuple : frameEntry W e ∘ Fin.cons g (fun _ : Fin 1 => u) =
      Fin.cons (frameEntry W e g) (fun _ => frameEntry W e u) := by funext b; exact Fin.cases rfl (fun _ => rfl) b
  rw [tuple]
  exact one_leaf_tensor _ V _ _ U _ k window slice ms inc intW kin _ _

end AFEquality.Extrusion.WallLeaf
