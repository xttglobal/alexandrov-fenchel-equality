/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NormalFormQuadricGerms

/-! A straight transverse segment in each parameter rectangle supplies
the dense double germs required on the whole selected substrip. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter Module RuledQuadric
open scoped Topology

/-- The two-sided germ delivered by the transverse section of one rectangle. -/
def transverseSegmentIn (Ω : Set (Space 3)) (G : Fin 3 → Space 3 → ℝ)
    (W : Set (Space 3)) : Prop :=
  ∃ z∈W, ∃ v : Sphere 3, v.val∈gapFlatSpace Ω (G 1) z ∧ ∀ᶠ h : ℝ in 𝓝 0, z+h • v.val∈W

theorem dense_double_segments_of_rectangles {Ω : Set (Space 3)} {G : Fin 3 → Space 3 → ℝ}
    {B : ℝ × ℝ → Space 3} {a b c d : ℝ}
    (cont : ContinuousOn B (Ioo a b ×ˢ Ioo c d))
    (extreme : ∀ z ∈ B '' (Ioo a b ×ˢ Ioo c d), extremeOn Ω G z)
    (sections : ∀ {l r u v : ℝ}, l<r → u<v → Ioo l r ⊆ Ioo a b → Ioo u v ⊆ Ioo c d →
      transverseSegmentIn Ω G (B '' (Ioo l r ×ˢ Ioo u v))) :
    let W := B '' (Ioo a b ×ˢ Ioo c d)
    ∀ z∈W, z∈closure {w | extremeOn Ω G w ∧ ∃ u : Sphere 3, u.val∈gapFlatSpace Ω (G 1) w ∧
      ∀ᶠ h : ℝ in 𝓝 0, w+h • u.val∈W} := by
  intro W z hz
  obtain ⟨⟨s,t⟩,hst,rfl⟩ := hz
  rw [mem_closure_iff_nhds]
  intro O nb
  let Ω' := Ioo a b ×ˢ Ioo c d
  have openD : IsOpen Ω' := isOpen_Ioo.prod isOpen_Ioo
  have pre : B ⁻¹' O ∈ 𝓝 (s,t) :=
    ((cont (s,t) hst).continuousAt (openD.mem_nhds hst)).preimage_mem_nhds nb
  obtain ⟨U,su,V,tv,box⟩ := mem_nhds_prod_iff.mp (inter_mem (openD.mem_nhds hst) pre)
  obtain ⟨l,r,slr,subU⟩ := mem_nhds_iff_exists_Ioo_subset.mp su
  obtain ⟨u,v,tuv,subV⟩ := mem_nhds_iff_exists_Ioo_subset.mp tv
  have subBox : Ioo l r ×ˢ Ioo u v ⊆ Ω' ∩ B ⁻¹' O := (Set.prod_mono subU subV).trans box
  have subl : Ioo l r ⊆ Ioo a b := fun z hz => (subBox (show (z,t)∈_ from ⟨hz,tuv⟩)).1.1
  have subr : Ioo u v ⊆ Ioo c d := fun z hz => (subBox (show (s,z)∈_ from ⟨slr,hz⟩)).1.2
  obtain ⟨m,mid,n,flat,germ⟩ := sections (slr.1.trans slr.2) (tuv.1.trans tuv.2) subl subr
  have inc : B '' (Ioo l r ×ˢ Ioo u v) ⊆ W := image_mono (Set.prod_mono subl subr)
  have inO : m∈O := by obtain ⟨st,hs,eq⟩ := mid; exact eq ▸ (subBox hs).2
  exact ⟨m,inO,extreme m (inc mid),n,flat,germ.mono fun _ h => inc h⟩

end AFEquality.Parabolic
