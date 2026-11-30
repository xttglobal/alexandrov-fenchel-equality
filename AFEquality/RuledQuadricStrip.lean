/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledQuadricSkewLines
import AFEquality.RuledQuadricChart

/-! An open interval of the first of three skew lines, swept out by
transversals, fills a relatively open subset of their quadric. The proof
uses the continuous projection onto the base in homogeneous coordinates. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Set Metric Module Filter
open scoped Topology

private theorem proportional {u v : ℝ × ℝ} (hu : u ≠ 0)
    (det : v.2*u.1-u.2*v.1=0) : ∃ t : ℝ, t • u=v := by
  by_cases h : u.1=0
  · have nz : u.2 ≠ 0 := fun e => hu (Prod.ext h e)
    have zero : v.1=0 := (mul_eq_zero.mp (by linarith [show v.2*u.1=0 by rw [h,mul_zero]] :
      u.2*v.1=0)).resolve_left nz
    refine ⟨v.2/u.2,Prod.ext ?_ ?_⟩
    · simp [h,zero]
    · exact div_mul_cancel₀ _ nz
  · refine ⟨v.1/u.1,Prod.ext (div_mul_cancel₀ _ h) ?_⟩
    change v.1/u.1*u.2=v.2
    field_simp
    linarith [mul_comm u.2 v.1]

private theorem line_contained_of_hits (H : Submodule ℝ Homogeneous) {b v x y : Space 3}
    (hx : x ∈ affineLine b v) (hy : y ∈ affineLine b v) (ne : x ≠ y)
    (X : (x,1) ∈ H) (Y : (y,1) ∈ H) {z : Space 3} (hz : z ∈ affineLine b v) : (z,1) ∈ H := by
  obtain ⟨s,rfl⟩ := hx
  obtain ⟨t,rfl⟩ := hy
  obtain ⟨r,rfl⟩ := hz
  have den : t-s ≠ 0 := sub_ne_zero.mpr (fun h => ne (h ▸ rfl))
  let c := (r-s)/(t-s)
  have coef : (1-c)*s+c*t=r := by
    change (1-(r-s)/(t-s))*s+(r-s)/(t-s)*t=r
    field_simp
    ring
  have eq : (1-c) • ((b+s • v,1) : Homogeneous)+c • ((b+t • v,1) : Homogeneous)=(b+r • v,1) := by
    refine Prod.ext ?_ ?_
    · change (1-c) • (b+s • v)+c • (b+t • v)=b+r • v
      rw [smul_add,smul_add,smul_smul,smul_smul,add_add_add_comm,← add_smul,← add_smul,coef]
      simp
    · change (1-c)*(1:ℝ)+c*1=1
      ring
  exact eq ▸ H.add_mem (H.smul_mem _ X) (H.smul_mem _ Y)

/-- Three candidate transversal lines are pairwise skew if a swept strip
meets them in distinct points on each fibre and lies in no affine plane.
A homogeneous subspace of dimension at most three represents a plane or
a lower-dimensional projective subspace. -/
theorem complements_of_nonplanar_strip {ι : Type*} (a d : Fin 3 → Space 3) (nz : ∀ j, d j ≠ 0)
    (b v : ι → Space 3)
    (contacts : ∀ s i j, i ≠ j → ∃ x ∈ affineLine (b s) (v s) ∩ affineLine (a i) (d i),
      ∃ y ∈ affineLine (b s) (v s) ∩ affineLine (a j) (d j), x ≠ y)
    (nonplanar : ∀ H : Submodule ℝ Homogeneous, finrank ℝ H ≤ 3 →
      ∃ s z, z ∈ affineLine (b s) (v s) ∧ (z,1) ∉ H) :
    ∀ i j, i ≠ j → IsCompl (projectiveLine (a i) (d i)) (projectiveLine (a j) (d j)) := by
  intro i j ij
  let U := projectiveLine (a i) (d i)
  let V := projectiveLine (a j) (d j)
  have dimU : finrank ℝ U=2 := projectiveLine_rank _ (nz i)
  have dimV : finrank ℝ V=2 := projectiveLine_rank _ (nz j)
  have dimSum : 3 < finrank ℝ (U ⊔ V : Submodule ℝ Homogeneous) := by
    by_contra! small
    obtain ⟨s,z,hz,out⟩ := nonplanar (U ⊔ V) small
    obtain ⟨x,⟨xf,xi⟩,y,⟨yf,yj⟩,ne⟩ := contacts s i j ij
    exact out (line_contained_of_hits _ xf yf ne (Submodule.mem_sup_left ((mem_projectiveLine_iff ..).mpr xi))
      (Submodule.mem_sup_right ((mem_projectiveLine_iff ..).mpr yj)) hz)
  have rank := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [dimU,dimV] at rank
  have dimInf : finrank ℝ (U ⊓ V : Submodule ℝ Homogeneous)=0 := by omega
  have top : U ⊔ V=⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [show finrank ℝ Homogeneous=4 by simp [Homogeneous,finrank_prod]]
    omega)
  exact ⟨disjoint_iff.mpr (Submodule.finrank_eq_zero.mp dimInf),codisjoint_iff.mpr top⟩

/-- The open-patch part of the skew-line argument. At every
base point in the window we require a transversal of the three fixed
lines whose portion in the window is in E. The choice of transversal
does not require a continuity hypothesis. -/
theorem open_quadric_and_lines_from_transversals (a d : Fin 3 → Space 3) (nz : ∀ i, d i ≠ 0)
    (comp : ∀ i j, i ≠ j → IsCompl (projectiveLine (a i) (d i)) (projectiveLine (a j) (d j)))
    {B E : Set (Space 3)} (openB : IsOpen B) {p : Space 3} (hp : p ∈ B) (base : p ∈ affineLine (a 0) (d 0))
    (sweep : ∀ b ∈ B ∩ affineLine (a 0) (d 0), ∃ v : Space 3, v ≠ 0 ∧
      (∀ i, (affineLine b v ∩ affineLine (a i) (d i)).Nonempty) ∧ B ∩ affineLine b v ⊆ E) :
    ∃ (T : Transformation) (O : Set (Space 3)), IsOpen O ∧ p ∈ O ∧ O ⊆ B ∧
      splitForm (T (p,1))=0 ∧
      (∀ b v, v≠0 → (∀ i, (affineLine b v ∩ affineLine (a i) (d i)).Nonempty) →
        ∀ x∈affineLine b v, splitForm (T (x,1))=0) ∧
      ∀ x ∈ O, splitForm (T (x,1))=0 → x ∈ E := by
  let U (i : Fin 3) := projectiveLine (a i) (d i)
  let uv := comp 0 1 (by decide)
  let uw := comp 0 2 (by decide)
  let vw := comp 1 2 (by decide)
  let W := U 2
  let J := skewFrame (U 0) (U 1) W uv uw vw
  let A : W ≃ₗ[ℝ] ℝ × ℝ := LinearEquiv.ofFinrankEq _ _ (by
    rw [show finrank ℝ W=2 from projectiveLine_rank _ (nz 2),finrank_prod]
    simp)
  let T := J.trans ((A.prodCongr A).trans matrixCoordinates)
  let π : Homogeneous →ₗ[ℝ] Homogeneous := J.symm.toLinearMap.comp ((LinearMap.inl ℝ W W).comp
    ((LinearMap.fst ℝ W W).comp J.toLinearMap))
  have coords (z : Homogeneous) : J (π z)=((J z).1,0) := J.apply_symm_apply _
  have inbase (z : Homogeneous) : π z ∈ U 0 := (skewFrame_left uv uw vw).mp (congrArg Prod.snd (coords z))
  have pzero : (J (p,1)).2=0 := (skewFrame_left uv uw vw).mpr ((mem_projectiveLine_iff ..).mpr base)
  have same : π (p,1)=(p,1) := J.injective ((coords _).trans (Prod.ext rfl pzero.symm))
  let shadow (x : Space 3) := π (x,1)
  let foot (x : Space 3) := (shadow x).2⁻¹ • (shadow x).1
  have hs : Continuous shadow := π.continuous_of_finiteDimensional.comp (continuous_id.prodMk continuous_const)
  have wp : (shadow p).2=1 := congrArg Prod.snd same
  have fp : foot p=p := by simp [foot,shadow,same]
  have cf : ContinuousAt foot p :=
    (hs.snd.continuousAt.inv₀ (wp.trans_ne one_ne_zero)).smul hs.fst.continuousAt
  have fbNear : ∀ᶠ x in 𝓝 p, foot x ∈ B := cf (openB.mem_nhds (fp.symm ▸ hp))
  have near : ∀ᶠ x in 𝓝 p, (shadow x).2 ≠ 0 ∧ foot x ∈ B ∧ x ∈ B :=
    (hs.snd.continuousAt.eventually_ne (wp.trans_ne one_ne_zero)).and
      (fbNear.and (openB.mem_nhds hp))
  obtain ⟨O,sub,op,mem⟩ := _root_.mem_nhds_iff.mp near
  have determinant (z : Homogeneous) :
      splitForm (T z)=(A (J z).2).2*(A (J z).1).1-(A (J z).1).2*(A (J z).2).1 := by
    simp [T,splitForm,matrixCoordinates]
  have lines (b v : Space 3) (nzv : v≠0)
      (hit : ∀ i, (affineLine b v ∩ affineLine (a i) (d i)).Nonempty)
      (x : Space 3) (hx : x∈affineLine b v) : splitForm (T (x,1))=0 := by
    let P := projectiveLine b v
    have hits (i : Fin 3) : ∃ z ∈ P, z ∈ U i ∧ z ≠ 0 := by
      obtain ⟨q,hq,hq'⟩ := hit i
      exact ⟨(q,1),(mem_projectiveLine_iff ..).mpr hq,(mem_projectiveLine_iff ..).mpr hq',
        fun h => one_ne_zero (congrArg Prod.snd h)⟩
    obtain ⟨c,_,eq⟩ := skew_transversal uv uw vw P (projectiveLine_rank _ nzv) (hits 0) (hits 1) (hits 2)
    have both : J (x,1) ∈ (ℝ ∙ c).prod (ℝ ∙ c) :=
      eq ▸ Submodule.mem_map_of_mem (show (x,1)∈P from (mem_projectiveLine_iff ..).mpr hx)
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp both.1
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp both.2
    rw [determinant,← hs,← ht,map_smul,map_smul]
    simp
    ring
  refine ⟨T,O,op,mem,fun x hx => (sub hx).2.2,by simp [determinant,pzero],lines,?_⟩
  intro x hx eq
  obtain ⟨den,fb,xb⟩ := sub hx
  let k := (shadow x).2
  have norm : (foot x,1) = k⁻¹ • shadow x := Prod.ext rfl (inv_mul_cancel₀ den).symm
  have fbLine : foot x ∈ affineLine (a 0) (d 0) := (mem_projectiveLine_iff ..).mp
    (norm ▸ (U 0).smul_mem k⁻¹ (inbase (x,1)))
  obtain ⟨v,vn,hit,toE⟩ := sweep (foot x) ⟨fb,fbLine⟩
  let P := projectiveLine (foot x) v
  have meet (j : Fin 3) : ∃ z ∈ P, z ∈ U j ∧ z ≠ 0 := by
    obtain ⟨y,hy,hy'⟩ := hit j
    exact ⟨(y,1),(mem_projectiveLine_iff ..).mpr hy,(mem_projectiveLine_iff ..).mpr hy',
      fun bad => one_ne_zero (congrArg Prod.snd bad)⟩
  obtain ⟨c,_,image⟩ := skew_transversal uv uw vw P (projectiveLine_rank _ vn) (meet 0) (meet 1) (meet 2)
  have footP : (foot x,1) ∈ P := (mem_projectiveLine_iff ..).mpr ⟨0,by simp⟩
  have lift : k • (foot x,1)=shadow x := by rw [norm,smul_smul,mul_inv_cancel₀ den,one_smul]
  have member : J (shadow x) ∈ (ℝ ∙ c).prod (ℝ ∙ c) :=
    image ▸ Submodule.mem_map_of_mem (show shadow x ∈ P from lift ▸ P.smul_mem k footP)
  have first : (J (x,1)).1 ∈ ℝ ∙ c := (coords (x,1) ▸ member).1
  have nzfirst : (J (x,1)).1 ≠ 0 := by
    intro h
    have zero : J (shadow x)=0 := (coords _).trans (Prod.ext h rfl)
    exact den (congrArg Prod.snd (J.map_eq_zero_iff.mp zero))
  obtain ⟨t,ht⟩ := proportional (A.map_ne_zero_iff.mpr nzfirst) ((determinant _).symm.trans eq)
  have scale : t • (J (x,1)).1=(J (x,1)).2 := A.injective (by rw [map_smul,ht])
  have both : J (x,1) ∈ (ℝ ∙ c).prod (ℝ ∙ c) := ⟨first,scale ▸ (ℝ ∙ c).smul_mem t first⟩
  obtain ⟨z,hz,eqz⟩ := (image.symm ▸ both : J (x,1) ∈ P.map J.toLinearMap)
  exact toE ⟨xb,(mem_projectiveLine_iff ..).mp (J.injective eqz ▸ hz)⟩

theorem open_quadric_from_transversals (a d : Fin 3 → Space 3) (nz : ∀ i, d i ≠ 0)
    (comp : ∀ i j, i ≠ j → IsCompl (projectiveLine (a i) (d i)) (projectiveLine (a j) (d j)))
    {B E : Set (Space 3)} (openB : IsOpen B) {p : Space 3} (hp : p ∈ B) (base : p ∈ affineLine (a 0) (d 0))
    (sweep : ∀ b ∈ B ∩ affineLine (a 0) (d 0), ∃ v : Space 3, v ≠ 0 ∧
      (∀ i, (affineLine b v ∩ affineLine (a i) (d i)).Nonempty) ∧ B ∩ affineLine b v ⊆ E) :
    ∃ (T : Transformation) (O : Set (Space 3)), IsOpen O ∧ p ∈ O ∧ O ⊆ B ∧
      splitForm (T (p,1))=0 ∧ ∀ x ∈ O, splitForm (T (x,1))=0 → x ∈ E := by
  obtain ⟨T,O,o,pO,sub,pQ,_,h⟩ := open_quadric_and_lines_from_transversals a d nz comp openB hp base sweep
  exact ⟨T,O,o,pO,sub,pQ,h⟩

/-- A nonplanar extreme strip meeting three lines in distinct points gives
a centered null chart on the standard paraboloid. The incidences are the
inputs supplied by the two segment extractions. -/
theorem normal_form_from_extreme_strip {Ω D B : Set (Space 3)}
    (ho : IsOpen Ω) (hd : IsOpen D) (compact : IsCompact (closure D)) (inc : closure D ⊆ Ω)
    (op : IsOpen B) (within : B ⊆ D) (F : Fin 3 → Space 3 → ℝ) (hf : ∀ j, ConvexOn ℝ Ω (F j))
    (zero : mixedMongeAmpereMass Ω D F=0)
    (a d : Fin 3 → Space 3) (nz : ∀ j, d j ≠ 0) {p : Space 3} (hp : p ∈ B)
    (base : p ∈ affineLine (a 0) (d 0))
    (v : Space 3 → Space 3)
    (contacts : ∀ b ∈ B ∩ affineLine (a 0) (d 0), ∀ i j : Fin 3, i ≠ j →
      ∃ x ∈ affineLine b (v b) ∩ affineLine (a i) (d i),
      ∃ y ∈ affineLine b (v b) ∩ affineLine (a j) (d j), x ≠ y)
    (nonplanar : ∀ H : Submodule ℝ Homogeneous, finrank ℝ H ≤ 3 →
      ∃ b ∈ B ∩ affineLine (a 0) (d 0), ∃ z ∈ affineLine b (v b), (z,1) ∉ H)
    (sweep : ∀ b ∈ B ∩ affineLine (a 0) (d 0), ∀ x ∈ B ∩ affineLine b (v b), extremeOn Ω F x) :
    ∃ (M : Transformation) (R r : ℝ), 0<R ∧ 0<r ∧ chart M p=0 ∧ weight M p=1 ∧
      MapsTo (chart M.symm) (ball 0 R) B ∧
      (∀ j, ConvexOn ℝ (ball 0 R) (perspective M.symm (F j))) ∧
      mixedMongeAmpereMass (ball 0 R) (ball 0 R) (fun j => perspective M.symm (F j))=0 ∧
      (∀ y ∈ ball 0 R, extremeOn (ball 0 R) (fun j => perspective M.symm (F j)) y ↔
        extremeOn Ω F (chart M.symm y)) ∧
      ∀ s t : ℝ, |s|<r → |t|<r → Parabolic.gridPoint s t ∈ ball 0 (R/4) ∧
        extremeOn (ball 0 R) (fun j => perspective M.symm (F j)) (Parabolic.gridPoint s t) := by
  let S := B ∩ affineLine (a 0) (d 0)
  have comp := complements_of_nonplanar_strip a d nz (fun b : S => b.val) (fun b => v b.val)
    (fun b => contacts _ b.property) (fun H small => by
      obtain ⟨b,hb,z,hz,out⟩ := nonplanar H small
      exact ⟨⟨b,hb⟩,z,hz,out⟩)
  have hit (b : Space 3) (hb : b ∈ S) : ∀ i, (affineLine b (v b) ∩ affineLine (a i) (d i)).Nonempty := by
    intro i
    obtain ⟨j,hj⟩ := exists_ne i
    obtain ⟨x,hx,_⟩ := contacts b hb i j hj.symm
    exact ⟨x,hx⟩
  have nv (b : Space 3) (hb : b ∈ S) : v b ≠ 0 := by
    obtain ⟨x,⟨⟨s,hs⟩,_⟩,y,⟨⟨t,ht⟩,_⟩,ne⟩ := contacts b hb 0 1 (by decide)
    intro h
    simp [h] at hs ht
    exact ne (hs.trans ht.symm)
  obtain ⟨T,O,openO,pO,sub,qp,patch⟩ := open_quadric_from_transversals a d nz comp op hp base
    (E:={x | extremeOn Ω F x}) (fun b hb => ⟨v b,nv b hb,hit b hb,fun x hx => sweep b hb x hx⟩)
  obtain ⟨M,R,r,hR,hr,atP,wp,_,into,cv,null,ext,_,grid⟩ :=
    normal_form_on_extreme_quadric ho hd compact inc openO (sub.trans within) F hf zero T p pO qp patch
  exact ⟨M,R,r,hR,hr,atP,wp,into.mono_right sub,cv,null,ext,grid⟩

end AFEquality.RuledQuadric
