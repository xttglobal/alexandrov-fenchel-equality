/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.FullFlatCell

/-! Relatively open discs with constant subdifferentials inside the flat
of a tuple. These discs provide the patches for transverse probes. -/

noncomputable section
namespace AFEquality.Separator
open Set Filter Metric
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every subspace of the direction space of a convex set gives a whole
relative neighborhood of its base point in the set. -/
theorem relative_patch_of_lineGerms {Z : Set E} (hz : Convex ℝ Z) {x : E} (hx : x ∈ Z)
    (V : Submodule ℝ E) (inc : V ≤ lineGerms Z hz x hx) :
    ∀ᶠ w : V in 𝓝 0, x+(w:E) ∈ Z := by
  let C := {w : V | x+(w:E) ∈ Z}
  have cv : Convex ℝ C := by
    intro u hu v hv a b ha hb sum
    change x+(a • (u:E)+b • (v:E)) ∈ Z
    convert hz hu hv ha hb sum using 1
    change x+(a • (u:E)+b • (v:E)) = a • (x+(u:E))+b • (x+(v:E))
    calc
      _ = (a+b) • x+(a • (u:E)+b • (v:E)) := by rw [sum,one_smul]
      _ = _ := by module
  have h₀ : (0:V) ∈ C := by simpa [C] using hx
  have top : lineGerms C cv 0 h₀ = ⊤ := by
    apply top_unique
    intro v _
    have germ := inc v.property
    change ∀ᶠ t : ℝ in 𝓝 0, x+t • (v:E) ∈ Z at germ
    change ∀ᶠ t : ℝ in 𝓝 0, x+((0+t • v:V):E) ∈ Z
    simpa only [zero_add,Submodule.coe_smul_of_tower] using germ
  exact mem_interior_iff_mem_nhds.mp ((lineGerms_eq_top_iff cv h₀).mp top)

/-- On an open disc of contacts, all subgradients have the same restriction
to the direction subspace, and each occurs throughout the disc. -/
theorem subgradOn_constant_relative_patch {Ω : Set E} {φ : E → ℝ} (x : E) (V : Submodule ℝ E)
    {U : Set V} (hu : IsOpen U) {p : E →L[ℝ] ℝ}
    (contact : ∀ w ∈ U, x+(w:E) ∈ Parabolic.contactSet Ω φ p)
    {a b : V} (ha : a ∈ U) (hb : b ∈ U) : subgradOn Ω φ (x+(a:E)) = subgradOn Ω φ (x+(b:E)) := by
  have transfer (v w : V) (hv : v ∈ U) (hw : w ∈ U) (q : E →L[ℝ] ℝ)
      (hq : q ∈ subgradOn Ω φ (x+(v:E))) : q ∈ subgradOn Ω φ (x+(w:E)) := by
    let l := (p-q).comp V.subtypeL
    have min : IsLocalMin l v := by
      filter_upwards [hu.mem_nhds hv] with t ht
      have ineq := hq _ (contact t ht).1
      have intercept := Parabolic.contact_intercept (contact t ht) (contact v hv)
      simp only [map_add,map_sub] at ineq intercept
      change p (v:E)-q (v:E) ≤ p (t:E)-q (t:E)
      linarith
    have zero : l = 0 := min.hasFDerivAt_eq_zero l.hasFDerivAt
    have agree (u : V) : p (u:E) = q (u:E) :=
      sub_eq_zero.mp (congrArg (fun f : V →L[ℝ] ℝ => f u) zero)
    have intercept := Parabolic.contact_intercept (contact w hw) (contact v hv)
    intro y hy
    have lower := hq y hy
    simp only [map_sub,map_add,agree] at lower intercept ⊢
    linarith
  exact Set.ext fun q => ⟨transfer a b ha hb q,transfer b a hb ha q⟩

/-- A common flat for a finite family admits one relative ball on which
every entire subdifferential is constant, including nonsingleton fibers. -/
theorem common_flat_patch {ι : Type*} [Finite ι] {Ω : Set E} (ho : IsOpen Ω) {x : E} (hx : x ∈ Ω)
    (F : ι → E → ℝ) (hf : ∀ i, ConvexOn ℝ Ω (F i)) (V : Submodule ℝ E)
    (inc : ∀ i d, d ∈ V → d ∈ flatDirectionsOn Ω (F i) x) :
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ ball (0:V) r, x+(w:E) ∈ Ω ∧
      ∀ i, subgradOn Ω (F i) (x+(w:E)) = subgradOn Ω (F i) x := by
  choose p hp using fun i => subgradOn_nonempty ho (hf i) hx
  have each (i) : ∀ᶠ w : V in 𝓝 0, x+(w:E) ∈ Parabolic.contactSet Ω (F i) (p i) := by
    apply relative_patch_of_lineGerms (Parabolic.convex_contactSet (hf i) _) ⟨hx,hp i⟩ V
    intro d hd
    have mem := inc i d hd
    rw [flatDirectionsOn_eq_lineGerms (hf i) hx (hp i)] at mem
    exact mem
  have cont : Continuous (fun w : V => x+(w:E)) := continuous_const.add continuous_subtype_val
  have inside : ∀ᶠ w : V in 𝓝 0, x+(w:E) ∈ Ω := (cont.tendsto 0) (by simpa using ho.mem_nhds hx)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inside.and (eventually_all.mpr each))
  refine ⟨r,hr,fun w hw => ⟨(sub hw).1,fun i => ?_⟩⟩
  simpa only [Submodule.coe_zero,add_zero] using subgradOn_constant_relative_patch x V isOpen_ball
    (fun t ht => (sub ht).2 i) hw (mem_ball_self hr)

end AFEquality.Separator
