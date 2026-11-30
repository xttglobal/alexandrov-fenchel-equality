/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ConjugateHessianDisintegrationDuality

/-! Extracting the mixed coefficient of the planar graph exchange. -/

noncomputable section
namespace AFEquality.ConjugateHessianDisintegration
open Set Filter MeasureTheory Extrusion Extrusion.WallLeaf
open scoped Topology NNReal ENNReal RealInnerProductSpace

private theorem local_subgrad {K L : Set (Space 2)} {f g : Space 2 → ℝ} {x : Space 2}
    (hf : ConvexOn ℝ K f) (hg : ConvexOn ℝ L g) (hk : K ∈ 𝓝 x) (hl : L ∈ 𝓝 x)
    (eq : f =ᶠ[𝓝 x] g) : subgradOn K f x = subgradOn L g x := by
  ext p
  rw [subgradOn_iff_min,subgradOn_iff_min]
  have agree : (fun y => f y-p y) =ᶠ[𝓝 x] (fun y => g y-p y) := eq.sub EventuallyEq.rfl
  constructor
  · exact fun H => IsMinOn.of_isLocalMinOn_of_convexOn (mem_of_mem_nhds hl)
      (((H.isLocalMin hk).congr agree).on _) (hg.sub (p.toLinearMap.concaveOn hg.1))
  · exact fun H => IsMinOn.of_isLocalMinOn_of_convexOn (mem_of_mem_nhds hk)
      (((H.isLocalMin hl).congr agree.symm).on _) (hf.sub (p.toLinearMap.concaveOn hf.1))

private theorem diagonal_mass (V : MixedChartWindow 2) (i : Fin 3) (f : V.Entry)
    {K D : Set (Space 2)} {g : Space 2 → ℝ} (hg : ConvexOn ℝ K g)
    (ms : MeasurableSet D) (inc : D ⊆ interior V.region) (inside : D ⊆ interior K)
    (agree : ∀ x ∈ D, f.val =ᶠ[𝓝 x] g) :
    (V.mass i (fun _ => f)).real D = mongeAmpereMass K D g := by
  let P := V.representative i f
  change ((bodyChartMeasure i (fun _ => P)).restrict (interior V.region)).real D = _
  rw [measureReal_restrict_apply ms,inter_eq_left.mpr inc]
  unfold Measure.real mongeAmpereMass
  rw [diagonal_bodyChartMeasure]
  congr 2
  ext p
  change (∃ x ∈ D, innerSL ℝ p ∈ _) ↔ ∃ x ∈ D, innerSL ℝ p ∈ _
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  have eq := ((V.representative_eq i f).mono interior_subset).eventuallyEq_of_mem
    (isOpen_interior.mem_nhds (inc hx))
  rw [local_subgrad (convexOn_chartFunction i P) hg univ_mem
    (mem_interior_iff_mem_nhds.mp (inside hx)) (eq.trans (agree x hx))]

private def combine (V : MixedChartWindow 2) (f q : V.Entry) (t : ℝ≥0) : V.Entry :=
  V.addEntry (V.scaleEntry t q) f

private theorem mass_polynomial (V : MixedChartWindow 2) (i : Fin 3)
    (f q : V.Entry) (t : ℝ≥0) (D : Set (Space 2)) :
    (V.mass i (fun _ => combine V f q t)).real D =
      (pairMass V i f f).real D + 2*(t:ℝ)*(pairMass V i f q).real D +
      (t:ℝ)^2*(pairMass V i q q).real D := by
  let h := combine V f q t
  have left (u : V.Entry) : (pairMass V i h u).real D =
      (t:ℝ)*(pairMass V i q u).real D+(pairMass V i f u).real D := by
    have eq : pairMass V i h u = (t:ℝ≥0∞) • pairMass V i q u+pairMass V i f u :=
      V.mass_smul_add i t q f h _ (fun _ _ => rfl)
    rw [eq,measureReal_add_apply _ (measure_ne_top _ _),measureReal_ennreal_smul_apply]
    · rfl
    · rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
  have self : V.mass i (fun _ => h) = pairMass V i h h := by
    congr 1
    funext k
    fin_cases k <;> rfl
  change (V.mass i (fun _ => h)).real D = _
  rw [self,left,pairMass_comm V i q h,pairMass_comm V i f h,left,left,pairMass_comm V i q f]
  ring

private theorem convex_quad {A : Space 2 →ₗ[ℝ] Space 2} (sym : ∀ x y, ⟪A x,y⟫ = ⟪A y,x⟫)
    (pos : ∀ x, 0 ≤ ⟪A x,x⟫) {K : Set (Space 2)} (cv : Convex ℝ K) :
    ConvexOn ℝ K (quad A) := by
  refine ⟨cv,?_⟩
  intro x hx y hy a b ha hb hab
  have h := mul_nonneg (mul_nonneg ha hb) (pos (x-y))
  simp only [map_sub,inner_sub_left,inner_sub_right,sym y x] at h
  simp only [quad,map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,sym y x,smul_eq_mul]
  nlinarith only [h,congrArg (fun t : ℝ => a*t*⟪A x,x⟫) hab,
    congrArg (fun t : ℝ => b*t*⟪A y,y⟫) hab]

private def scaleEquiv (A : Space 2 ≃ₗ[ℝ] Space 2) (t : ℝ) (ht : t ≠ 0) :
    Space 2 ≃ₗ[ℝ] Space 2 :=
  A.trans (LinearEquiv.smulOfUnit (Units.mk0 t ht))

private theorem scaled_exchange {K : Set (Space 2)} (S : Slice K) {D : Set (Space 2)} (inc : D ⊆ K)
    (A : Space 2 ≃ₗ[ℝ] Space 2) (sym : ∀ x y, ⟪A x,y⟫ = ⟪A y,x⟫)
    (pos : ∀ x, 0 ≤ ⟪A x,x⟫) (t : ℝ) (ht : 0 < t) :
    mongeAmpereMass K D (fun x => t*quad A.toLinearMap x+S.f x) =
      t^2*|LinearMap.det A.toLinearMap| * mongeAmpereMass univ (S.point ⁻¹' D)
        (fun p => t⁻¹*quad A.symm.toLinearMap p+S.conjugate p) := by
  let B := scaleEquiv A t ht.ne'
  have act (x : Space 2) : B x=t • A x := rfl
  have inv (p : Space 2) : B.symm p=t⁻¹ • A.symm p := by
    apply B.injective
    rw [B.apply_symm_apply,act,map_smul,A.apply_symm_apply,smul_smul,mul_inv_cancel₀ ht.ne',one_smul]
  have lin : B.toLinearMap = t • A.toLinearMap := by ext1 x; exact act x
  have eq := perturbed_mongeAmpereMass S D inc B
    (fun x y => by rw [act,act,real_inner_smul_left,real_inner_smul_left,sym])
    (fun x => by rw [act,real_inner_smul_left]; exact mul_nonneg ht.le (pos x))
  have pr : (fun x => S.f x+quad B.toLinearMap x) = (fun x => t*quad A.toLinearMap x+S.f x) := by
    ext x
    change S.f x+⟪B x,x⟫/2 = _
    rw [act,real_inner_smul_left]
    change _ = t*(⟪A x,x⟫/2)+S.f x
    ring
  have du : (fun p => S.conjugate p+quad B.symm.toLinearMap p) =
      (fun p => t⁻¹*quad A.symm.toLinearMap p+S.conjugate p) := by
    ext p
    change S.conjugate p+⟪B.symm p,p⟫/2 = _
    rw [inv,real_inner_smul_left]
    change _ = t⁻¹*(⟪A.symm p,p⟫/2)+S.conjugate p
    ring
  rw [pr,du,lin,LinearMap.det_smul] at eq
  simpa [Space,abs_mul,abs_of_nonneg (sq_nonneg t),smul_eq_mul] using eq

/-- Polarized Alexandrov duality for an arbitrary positive definite test matrix.
Both sides are evaluated on the same set of subgradient pairs. -/
theorem mixed_duality {K : Set (Space 2)} (S : Slice K)
    (V W : MixedChartWindow 2) (i j : Fin 3)
    (f : V.Entry) (c : W.Entry) (A : Space 2 ≃ₗ[ℝ] Space 2)
    (sym : ∀ x y, ⟪A x,y⟫ = ⟪A y,x⟫) (pos : ∀ x, 0 ≤ ⟪A x,x⟫)
    (q : V.Entry) (r : W.Entry)
    (hq : q.val = quad A.toLinearMap) (hr : r.val = quad A.symm.toLinearMap)
    {D : Set (Space 2)} (ms : MeasurableSet D) (pr : D ⊆ interior V.region)
    (ins : D ⊆ interior K) (du : S.point ⁻¹' D ⊆ interior W.region)
    (hf : ∀ x ∈ D, f.val =ᶠ[𝓝 x] S.f)
    (hc : ∀ p ∈ S.point ⁻¹' D, c.val =ᶠ[𝓝 p] S.conjugate) :
    (pairMass V i f q).real D =
      |LinearMap.det A.toLinearMap| * (pairMass W j c r).real (S.point ⁻¹' D) := by
  let D' := S.point ⁻¹' D
  let det := |LinearMap.det A.toLinearMap|
  have invsym (x y : Space 2) : ⟪A.symm x,y⟫ = ⟪A.symm y,x⟫ := by
    simpa only [A.apply_symm_apply,real_inner_comm (A.symm x),real_inner_comm (A.symm y)] using
      (sym (A.symm y) (A.symm x))
  have invpos (x : Space 2) : 0 ≤ ⟪A.symm x,x⟫ := by
    simpa only [A.apply_symm_apply,real_inner_comm (A.symm x)] using pos (A.symm x)
  have poly (t : ℝ≥0) (ht : 0<t) :
      (pairMass V i f f).real D + 2*(t:ℝ)*(pairMass V i f q).real D + (t:ℝ)^2*(pairMass V i q q).real D =
      det*((t:ℝ)^2*(pairMass W j c c).real D' + 2*(t:ℝ)*(pairMass W j c r).real D' +
        (pairMass W j r r).real D') := by
    have tpos : 0 < (t:ℝ) := ht
    have ma := scaled_exchange S (ins.trans interior_subset) A sym pos (t:ℝ) tpos
    have eq := diagonal_mass V i (combine V f q t)
      ((ConvexOn.smul tpos.le (convex_quad (A:=A.toLinearMap) sym pos S.strict.1)).add S.strict.convexOn)
      ms pr ins (fun x hx => by
        change (fun y => (t:ℝ)*q.val y+f.val y) =ᶠ[𝓝 x] _
        rw [hq]
        exact EventuallyEq.rfl.add (hf x hx))
    have eq' := diagonal_mass W j (combine W c r t⁻¹)
      ((ConvexOn.smul (inv_nonneg.mpr tpos.le) (convex_quad (A:=A.symm.toLinearMap) invsym invpos convex_univ)).add S.convex_conjugate)
      (ms.preimage S.continuous_point.measurable) du (by simp)
      (fun p hp => by
        change (fun y => ((t:ℝ)⁻¹)*r.val y+c.val y) =ᶠ[𝓝 p] _
        rw [hr]
        exact EventuallyEq.rfl.add (hc p hp))
    change _ = mongeAmpereMass K D (fun x => (t:ℝ)*quad A.toLinearMap x+S.f x) at eq
    change _ = mongeAmpereMass univ (S.point ⁻¹' D)
      (fun p => (t:ℝ)⁻¹*quad A.symm.toLinearMap p+S.conjugate p) at eq'
    rw [← eq,← eq',mass_polynomial,mass_polynomial] at ma
    simp only [NNReal.coe_inv] at ma
    dsimp only [D',det]
    rw [ma]
    field_simp [tpos.ne']
    <;> ring
  have p1 := poly 1 (by norm_num)
  have p2 := poly 2 (by norm_num)
  have p3 := poly 3 (by norm_num)
  norm_num only [NNReal.coe_one,NNReal.coe_ofNat] at p1 p2 p3
  change _ = det * (pairMass W j c r).real D'
  linarith only [p1,p2,p3]

end AFEquality.ConjugateHessianDisintegration
