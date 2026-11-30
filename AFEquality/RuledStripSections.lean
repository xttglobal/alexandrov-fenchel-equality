/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RuledQuadricStrip
import AFEquality.NormalFormQuadricGerms

/-! Two transverse sections selected in successively smaller rectangles
determine a single quadric on the full length of every ruling above a
nondegenerate interval. The second parameter is never shortened. -/

noncomputable section
namespace AFEquality.RuledQuadric
open Set Metric Filter Module
open scoped Topology

/-- A line crossing the ruled surface in the indicated parameter rectangle.
The interval records its projection to the first parameter. -/
structure TransverseGraph (stem dir : ℝ → Space 3) (U V : Set ℝ) where
  left : ℝ
  right : ℝ
  extent : left<right
  within : Ioo left right ⊆ U
  height : ℝ → ℝ
  continuous : ContinuousOn height (Ioo left right)
  inside : ∀ s ∈ Ioo left right, height s ∈ V
  base : Space 3
  vector : Space 3
  nonzero : vector≠0
  onLine : ∀ s ∈ Ioo left right, stem s + height s • dir s ∈ affineLine base vector

/-- Three sections meeting every fibre at ordered heights are pairwise skew. -/
theorem skew_of_ordered_sections {I : Set ℝ} (stem dir : ℝ → Space 3)
    (dn : ∀ s ∈ I, dir s≠0) (a d : Fin 3 → Space 3) (nz : ∀ j, d j≠0)
    (t : Fin 3 → ℝ → ℝ) (ord : ∀ s ∈ I, StrictMono (fun j => t j s))
    (hit : ∀ s ∈ I, ∀ j, stem s + t j s • dir s ∈ affineLine (a j) (d j))
    (nonplanar : ∀ H : Submodule ℝ Homogeneous, finrank ℝ H ≤ 3 →
      ∃ s ∈ I, ∃ z ∈ affineLine (stem s) (dir s), (z,1) ∉ H) :
    ∀ i j : Fin 3, i≠j → IsCompl (projectiveLine (a i) (d i)) (projectiveLine (a j) (d j)) := by
  let contact (s : I) (j : Fin 3) := stem s+t j s • dir s
  have meet (s : I) (j) : contact s j ∈ affineLine (stem s) (dir s) ∩ affineLine (a j) (d j) :=
    ⟨⟨_,rfl⟩,hit s s.property j⟩
  have dist (s : I) : Function.Injective (contact s) := by
    intro j k eq
    have h : t j s • dir s=t k s • dir s := add_left_cancel eq
    exact (ord s s.property).injective ((smul_left_injective ℝ (dn s s.property)) h)
  exact complements_of_nonplanar_strip a d nz (fun s : I => stem s) (fun s : I => dir s)
    (fun s j k ne => ⟨_,meet s j,_,meet s k,fun h => ne (dist s h)⟩) (by
      intro H dim
      obtain ⟨s,si,v,mem,out⟩ := nonplanar H dim
      exact ⟨⟨s,si⟩,v,mem,out⟩)

/-- The unbounded affine fibres of a nonplanar strip lie on one quadric if
they meet three fixed lines at ordered heights. -/
theorem quadric_from_ordered_sections {I : Set ℝ} (stem dir : ℝ → Space 3)
    (dn : ∀ s ∈ I, dir s≠0) (a d : Fin 3 → Space 3) (nz : ∀ j, d j≠0)
    (t : Fin 3 → ℝ → ℝ) (ord : ∀ s ∈ I, StrictMono (fun j => t j s))
    (hit : ∀ s ∈ I, ∀ j, stem s + t j s • dir s ∈ affineLine (a j) (d j))
    (nonplanar : ∀ H : Submodule ℝ Homogeneous, finrank ℝ H ≤ 3 →
      ∃ s ∈ I, ∃ z ∈ affineLine (stem s) (dir s), (z,1) ∉ H) :
    ∃ T : Transformation, ∀ s ∈ I, ∀ u : ℝ, splitForm (T (stem s+u • dir s,1))=0 := by
  have comp := skew_of_ordered_sections stem dir dn a d nz t ord hit nonplanar
  obtain ⟨T,_,all⟩ := split_form_of_skew (comp 0 1 (by decide)) (comp 0 2 (by decide))
    (comp 1 2 (by decide)) (projectiveLine_rank _ (nz 2))
  refine ⟨T,?_⟩
  intro s si u
  have hits (j : Fin 3) : ∃ v ∈ projectiveLine (stem s) (dir s),
      v ∈ projectiveLine (a j) (d j) ∧ v≠0 := by
    let c := stem s+t j s • dir s
    have m : c∈affineLine (stem s) (dir s) ∩ affineLine (a j) (d j) := ⟨⟨_,rfl⟩,hit s si j⟩
    exact ⟨(c,1),(mem_projectiveLine_iff ..).mpr m.1,(mem_projectiveLine_iff ..).mpr m.2,
      fun h => one_ne_zero (congrArg Prod.snd h)⟩
  exact all _ (projectiveLine_rank _ (dn s si)) (hits 0) (hits 1) (hits 2) _
    ((mem_projectiveLine_iff ..).mpr ⟨u,rfl⟩)

/-- A dense supply of transverse sections in parameter rectangles produces
the two ordered graphs. Nonplanarity is tested on open first intervals. -/
theorem ordered_sections_of_rectangles (y e : Space 3) (en : e≠0) (D : ℝ → Space 3)
    {δ : ℝ} (dp : 0<δ) (dn : ∀ s ∈ Ioo (-δ) δ, D s≠0)
    (select : ∀ {a b c d : ℝ}, a<b → c<d → Ioo a b ⊆ Ioo (-δ) δ → Ioo c d ⊆ Ioo (-δ) δ →
      Nonempty (TransverseGraph (fun s => y+s • e) D (Ioo a b) (Ioo c d)))
    (twist : ∀ {a b : ℝ}, a<b → Ioo a b ⊆ Ioo (-δ) δ →
      ∀ H : Submodule ℝ Homogeneous, finrank ℝ H ≤ 3 →
        ∃ s ∈ Ioo a b, ∃ z ∈ affineLine (y+s • e) (D s), (z,1) ∉ H) :
    ∃ l h : ℝ, l<h ∧ Ioo l h ⊆ Ioo (-δ) δ ∧ ∃ a d : Fin 3 → Space 3,
      a 0=y ∧ d 0=e ∧ (∀ j, d j≠0) ∧
      (∀ i j : Fin 3, i≠j → IsCompl (projectiveLine (a i) (d i)) (projectiveLine (a j) (d j))) ∧
      ∀ s∈Ioo l h, ∀ j, (affineLine (y+s • e) (D s) ∩ affineLine (a j) (d j)).Nonempty := by
  have wd : -δ<δ := by linarith
  obtain ⟨high⟩ := select wd (show δ/2<δ by linarith) Subset.rfl
    (Ioo_subset_Ioo (by linarith) le_rfl)
  obtain ⟨low⟩ := select high.extent (show 0<δ/2 from half_pos dp) high.within
    (Ioo_subset_Ioo (by linarith) (by linarith))
  have small := low.within.trans high.within
  refine ⟨low.left,low.right,low.extent,small,?_⟩
  let A : Fin 3 → Space 3 := ![y,low.base,high.base]
  let V : Fin 3 → Space 3 := ![e,low.vector,high.vector]
  let times : Fin 3 → ℝ → ℝ := ![fun _ => 0,low.height,high.height]
  have nonzero (j : Fin 3) : V j≠0 := by
    fin_cases j
    · exact en
    · exact low.nonzero
    · exact high.nonzero
  have ord (s) (hs : s∈Ioo low.left low.right) : StrictMono (fun j => times j s) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact (low.inside s hs).1
    · exact (low.inside s hs).2.trans (high.inside s (low.within hs)).1
  have hit (s) (hs : s∈Ioo low.left low.right) (j) :
      y+s • e+times j s • D s∈affineLine (A j) (V j) := by
    fin_cases j
    · exact ⟨s,by simp [times,A,V]⟩
    · exact low.onLine s hs
    · exact high.onLine s (low.within hs)
  refine ⟨A,V,rfl,rfl,nonzero,skew_of_ordered_sections (fun s => y+s • e) D
    (fun s hs => dn s (small hs)) A V nonzero times ord hit (twist low.extent small),?_⟩
  exact fun s hs j => ⟨_,⟨_,rfl⟩,hit s hs j⟩

/-- A dense supply of transverse sections in parameter rectangles produces
the two ordered graphs. Nonplanarity is tested on open first intervals. -/
theorem quadric_from_rectangle_sections (y e : Space 3) (en : e≠0) (D : ℝ → Space 3)
    {δ : ℝ} (dp : 0<δ) (dn : ∀ s ∈ Ioo (-δ) δ, D s≠0)
    (select : ∀ {a b c d : ℝ}, a<b → c<d → Ioo a b ⊆ Ioo (-δ) δ → Ioo c d ⊆ Ioo (-δ) δ →
      Nonempty (TransverseGraph (fun s => y+s • e) D (Ioo a b) (Ioo c d)))
    (twist : ∀ {a b : ℝ}, a<b → Ioo a b ⊆ Ioo (-δ) δ →
      ∀ H : Submodule ℝ Homogeneous, finrank ℝ H ≤ 3 →
        ∃ s ∈ Ioo a b, ∃ z ∈ affineLine (y+s • e) (D s), (z,1) ∉ H) :
    ∃ a b : ℝ, a<b ∧ Ioo a b ⊆ Ioo (-δ) δ ∧
      ∃ T : Transformation, ∀ s ∈ Ioo a b, ∀ t : ℝ, splitForm (T ((y+s • e)+t • D s,1))=0 := by
  obtain ⟨l,h,lh,sub,A,V,_,_,nz,comp,meet⟩ :=
    ordered_sections_of_rectangles y e en D dp dn select twist
  obtain ⟨T,_,all⟩ := split_form_of_skew (comp 0 1 (by decide)) (comp 0 2 (by decide))
    (comp 1 2 (by decide)) (projectiveLine_rank _ (nz 2))
  refine ⟨l,h,lh,sub,T,?_⟩
  intro s hs t
  have hits (j : Fin 3) : ∃ z∈projectiveLine (y+s • e) (D s), z∈projectiveLine (A j) (V j) ∧ z≠0 := by
    obtain ⟨x,hx,hj⟩ := meet s hs j
    exact ⟨(x,1),(mem_projectiveLine_iff ..).mpr hx,(mem_projectiveLine_iff ..).mpr hj,
      fun h => one_ne_zero (congrArg Prod.snd h)⟩
  exact all _ (projectiveLine_rank _ (dn s (sub hs))) (hits 0) (hits 1) (hits 2) _
    ((mem_projectiveLine_iff ..).mpr ⟨t,rfl⟩)

end AFEquality.RuledQuadric
