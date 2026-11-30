/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ParabolicSpanning

/-! Compactness of boundary contacts and of the barycentric weights in
the no-crossing argument. The supporting covector may vary with the simplex. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter
open scoped Topology

/-- The first two steps of the envelope crossing theorem, up to the two
intermediate cross sections. The intersection of the flat through the
limiting point with the generating set contains only the two specified
ends. -/
theorem contact_segments_subsequence {k : ℕ} {S Ω : Set (Space 3)}
    (hs : IsCompact S) (ho : IsOpen Ω) (hin : S ⊆ Ω) {φ : Space 3 → ℝ}
    (hf : ConvexOn ℝ Ω φ) (p : ℕ → Space 3 →L[ℝ] ℝ)
    (v : ℕ → Fin (k+1) → Space 3) (w : ℕ → Fin (k+1) → ℝ)
    (hv : ∀ t j, v t j ∈ S ∩ contactSet Ω φ (p t))
    (hw : ∀ t, w t ∈ stdSimplex ℝ (Fin (k+1)))
    {x₀ a b : Space 3} (ha : a ≠ x₀) (hb : b ≠ x₀)
    (hx : Tendsto (fun t => ∑ j, w t j • v t j) atTop (𝓝 x₀))
    (ends : ∀ y ∈ S, y-x₀ ∈ symmetricFlatDirections φ x₀ → y = a ∨ y = b) :
    ∃ (ψ : ℕ → ℕ) (A B : ℕ → Space 3), StrictMono ψ ∧ Tendsto A atTop (𝓝 a) ∧ Tendsto B atTop (𝓝 b) ∧
      ∀ᶠ t in atTop, A t ∈ convexHull ℝ S ∩ contactSet Ω φ (p (ψ t)) ∧
        B t ∈ convexHull ℝ S ∩ contactSet Ω φ (p (ψ t)) ∧
        (∑ j, w (ψ t) j • v (ψ t) j) ∈ segment ℝ (A t) (B t) := by
  let Γ := {z : Space 3 × (Space 3 →L[ℝ] ℝ) | z.1 ∈ S ∧ z.2 ∈ subgradOn Ω φ z.1}
  have hc : IsCompact Γ := compact_subgradOn_graph ho hs hin hf
  let T := stdSimplex ℝ (Fin (k+1)) ×ˢ (univ.pi (fun _ : Fin (k+1) => Γ))
  have ht : IsCompact T := (isCompact_stdSimplex _ _).prod (isCompact_univ_pi fun _ => hc)
  let d (t : ℕ) := (w t,fun j => (v t j,p t))
  have hd (t) : d t ∈ T := ⟨hw t,fun j _ => ⟨(hv t j).1,(hv t j).2.2⟩⟩
  obtain ⟨c,hcT,ψ,hψ,lim⟩ := ht.tendsto_subseq hd
  let q := (c.2 0).2
  let u (j : Fin (k+1)) := (c.2 j).1
  have tw : Tendsto (fun t => (d (ψ t)).1) atTop (𝓝 c.1) := lim.fst_nhds
  have tv : Tendsto (fun t => (d (ψ t)).2) atTop (𝓝 c.2) := lim.snd_nhds
  have wlim (j) : Tendsto (fun t => w (ψ t) j) atTop (𝓝 (c.1 j)) :=
    tendsto_pi_nhds.mp tw j
  have pair (j) : Tendsto (fun t => (v (ψ t) j,p (ψ t))) atTop (𝓝 (c.2 j)) :=
    tendsto_pi_nhds.mp tv j
  have same (j) : (c.2 j).2 = q := tendsto_nhds_unique (pair j).snd_nhds (pair 0).snd_nhds
  have mem (j) : u j ∈ S ∩ contactSet Ω φ q := by
    obtain ⟨hS,hp⟩ := hcT.2 j trivial
    exact ⟨hS,hin hS,same j ▸ hp⟩
  have bar : ∑ j, c.1 j • u j = x₀ :=
    tendsto_nhds_unique (tendsto_finsetSum Finset.univ (fun j _ => (wlim j).smul (pair j).fst_nhds))
      (hx.comp hψ.tendsto_atTop)
  have endv (j : Fin (k+1)) (hj : 0 < c.1 j) : u j = a ∨ u j = b := by
    apply ends _ (mem j).1
    exact positive_contact_vertex_flat hf u (fun i => (mem i).2) c.1 hcT.1.1 hcT.1.2 bar hj
  obtain ⟨A,B,ta,tb,hAB⟩ := spanning_segments_of_two_limit_points wlim (fun j => (pair j).fst_nhds)
    (fun t j => (hw (ψ t)).1 j) (fun t => (hw (ψ t)).2) ha hb bar endv
    (fun t => (convex_convexHull ℝ S).inter (convex_contactSet hf (p (ψ t))))
    (fun t j => ⟨subset_convexHull ℝ S (hv (ψ t) j).1,(hv (ψ t) j).2⟩)
  exact ⟨ψ,A,B,hψ,ta,tb,hAB⟩

end AFEquality.Parabolic
