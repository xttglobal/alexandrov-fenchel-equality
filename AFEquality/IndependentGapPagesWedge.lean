/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.IndependentGapPagesArc
import AFEquality.IndependentGapPagesPropagation

/-! A uniform open wedge of two-dimensional partner flats
through the marked spine, missing the first direction of its frame. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Module RuledQuadric
open scoped Topology

theorem GapNullBall.independent_gap_wedge {Ω F a R} (S : GapNullBall Ω F a R)
    {x : Space 3} (hx : x∈ball a R) (ex : extremeOn Ω F x) {σ : Equiv.Perm (Fin 3)}
    (A : IndependentRulingFrame Ω F σ x) {η : ℝ} (ep : 0<η)
    (gap : ∀ t∈Ioo (0:ℝ) η, ¬extremeOn Ω F (x+t • A.basis 2)) :
    ∃ O : Set (Space 3), IsOpen O ∧ O.Nonempty ∧ ∀ z∈O,
      x∈gapRuling Ω (F (σ 1)) z ∧ A.basis 0∉gapFlatSpace Ω (F (σ 1)) z := by
  let B := A.basis
  obtain ⟨δ,dp,h,hp,prop⟩ := S.independent_gap_propagates hx ex A ep gap
  obtain ⟨ρ,pp,frame⟩ := A.neighborhood S hx ex
  let r := (R-dist x a)/4
  let H := min r h
  let d := min (min δ ρ) (r/16)
  let ztop := min (H/4) (r/8)
  have room : 0<R-dist x a := sub_pos.mpr hx
  have rp : 0<r := by dsimp [r]; positivity
  have Hp : 0<H := lt_min rp hp
  have sp : 0<d := lt_min (lt_min dp pp) (by positivity)
  have zp : 0<ztop := lt_min (by positivity) (by positivity)
  have hr : H≤r := min_le_left ..
  have hh : H≤h := min_le_right ..
  have dδ : d≤δ := (min_le_left ..).trans (min_le_left ..)
  have dρ : d≤ρ := (min_le_left ..).trans (min_le_right ..)
  have dr : d≤r/16 := min_le_right ..
  have zH : ztop≤H/4 := min_le_left ..
  have zr : ztop≤r/8 := min_le_right ..
  obtain ⟨l,u,lu,arc⟩ := S.independent_page_arc hx ex A sp
  let c (i : Fin 3) (z : Space 3) := B.coord i (z-x)
  let O := {z | |c 1 z|<r/4 ∧ 0<c 2 z ∧ c 2 z<ztop ∧ l*c 2 z<c 0 z ∧ c 0 z<u*c 2 z}
  have cc (i) : Continuous (c i) := (B.coord i).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  have op : IsOpen O := (isOpen_lt (cc 1).abs continuous_const).inter ((isOpen_lt continuous_const (cc 2)).inter
    ((isOpen_lt (cc 2) continuous_const).inter ((isOpen_lt (continuous_const.mul (cc 2)) (cc 0)).inter
      (isOpen_lt (cc 0) (continuous_const.mul (cc 2))))))
  have ne : O.Nonempty := by
    let g := ztop/2
    let m := (l+u)/2
    let v := x+((m*g) • B 0+g • B 2)
    have coords (i : Fin 3) : c i v=(m*g)*(if (0:Fin 3)=i then 1 else 0)+g*(if (2:Fin 3)=i then 1 else 0) := by
      simp [c,v,Basis.coord_apply,Basis.repr_self_apply,Finsupp.single_apply]
    refine ⟨v,?_⟩
    change |c 1 v|<_ ∧ 0<c 2 v ∧ c 2 v<_ ∧ _<c 0 v ∧ c 0 v<_
    have a : c 0 v=m*g := by rw [coords]; simp [show (2:Fin 3)≠0 by decide]
    have b : c 1 v=0 := by rw [coords]; simp [show (0:Fin 3)≠1 by decide,show (2:Fin 3)≠1 by decide]
    have c2 : c 2 v=g := by rw [coords]; simp [show (0:Fin 3)≠2 by decide]
    rw [a,b,c2,abs_zero]
    have gp : 0<g := half_pos zp
    exact ⟨by positivity,gp,half_lt_self zp,mul_lt_mul_of_pos_right (by dsimp [m]; linarith) gp,
      mul_lt_mul_of_pos_right (by dsimp [m]; linarith) gp⟩
  refine ⟨O,op,ne,?_⟩
  intro z hz
  obtain ⟨lat,up,top,left,right⟩ := hz
  let q := c 0 z/c 2 z
  have qq : q∈Ioo l u := ⟨(lt_div_iff₀ up).mpr left,(div_lt_iff₀ up).mpr right⟩
  obtain ⟨t,bd,ey,slope⟩ := arc q qq
  let y := x+t • B 1
  let w := A.facing y 2
  have distY : dist y x=|t| := by simp [y,B,dist_eq_norm,norm_smul,A.unit]
  have yc : r<R-dist y a := by
    have tri := dist_triangle y x a
    rw [distY] at tri
    dsimp [r] at dr ⊢; linarith
  have yb : y∈ball a R := show dist y a<R by linarith
  have near : dist y x<R-dist x a := by rw [distY]; dsimp [r] at dr; linarith
  have yline : y∈gapRuling Ω (F (σ 1)) x := AffineSubspace.mem_mk'.mpr (by simpa [y,B] using (gapFlatSpace Ω (F (σ 1)) x).smul_mem t (A.flat 1))
  have hρ : y∈ball x ρ := by apply mem_ball.mpr; rw [distY]; exact bd.trans_le dρ
  have f := frame y hρ ey
  have w2 : |B.coord 2 w-1|<1/4 := by simpa [B,w,Basis.coord_apply,Basis.repr_self_apply] using f.2 2 2
  have w1 : |B.coord 1 w|<1/4 := by simpa [B,w,Basis.coord_apply,Basis.repr_self_apply] using f.2 2 1
  have wp : 3/4<B.coord 2 w := by linarith [(abs_lt.mp w2).1]
  have den : 0<B.coord 2 w := by linarith
  let k := c 2 z/B.coord 2 w
  have kp : 0<k := div_pos up den
  have kH : k<H/2 := (div_lt_iff₀ den).mpr (by nlinarith [mul_pos Hp (sub_pos.mpr wp)])
  have kr : k<r/4 := (div_lt_iff₀ den).mpr (by nlinarith [mul_pos rp (sub_pos.mpr wp)])
  let s := c 1 z-t-k*B.coord 1 w
  have kb : |k*B.coord 1 w|<r/16 := by rw [abs_mul,abs_of_pos kp]; nlinarith [mul_lt_mul_of_pos_left w1 kp]
  have sb : |s|<r/2 := by
    change |c 1 z-t-k*B.coord 1 w|<r/2
    calc |c 1 z-t-k*B.coord 1 w| ≤ |c 1 z-t| + |k*B.coord 1 w| := abs_sub ..
         _ ≤ |c 1 z| + |t| + |k*B.coord 1 w| := add_le_add (abs_sub (c 1 z) t) le_rfl
         _ < r/2 := by linarith only [lat,bd,dr,kb,rp]
  have coeff : B.coord 0 w=q*B.coord 2 w := (div_eq_iff den.ne').mp slope
  have kEq : k*B.coord 2 w=c 2 z := div_mul_cancel₀ _ den.ne'
  have qEq : q*c 2 z=c 0 z := div_mul_cancel₀ _ up.ne'
  have rep : z=y+s • B 1+k • w := by
    apply B.ext_elem
    intro i
    have eq : B.coord i z=B.coord i x+c i z := by simp [c]
    change B.coord i z=B.coord i _
    rw [eq]
    simp only [y,map_add,map_smul,smul_eq_mul,Basis.coord_apply,Basis.repr_self_apply]
    fin_cases i
    · change _ = _ +t*0+s*0+k*B.coord 0 w
      rw [coeff,show k*(q*B.coord 2 w)=q*(k*B.coord 2 w) by ring,kEq,qEq]; simp only [mul_zero,add_zero] <;> rfl
    · change _ = _+t*1+s*1+k*B.coord 1 w
      dsimp [s]; ring
    · change _ = _+t*0+s*0+k*B.coord 2 w
      rw [kEq]; simp only [mul_zero,add_zero] <;> rfl
  have out := prop t (bd.trans_le dδ) y rfl ey
  let A' := IndependentRulingFrame.ofIndependent (σ:=σ) (A.facing y) out.1 (fun i => gapFacing_norm _ _)
    (fun i => gapFacing_mem (S.flat_chord yb ey (σ i)).1 _)
  have same := ((S.flat_chord hx ex _).2.choose_spec _ yline near).1
  have flat := S.independent_gap_ribbon yb ey (σ.injective.ne (by decide : (2:Fin 3)≠1))
    (A'.distinct S yb ey (by decide)) (gapFacing_norm _ _) (gapFacing_mem (S.flat_chord yb ey (σ 2)).1 _)
    (A.unit 1) (same.symm ▸ A.flat 1) Hp rp (hr.trans_lt yc) yc
    (fun t ht => out.2 t ⟨ht.1,ht.2.le.trans hh⟩) sb ⟨kp,kH⟩
  change gapRuling Ω (F (σ 1)) (y+s • B 1+k • w)=gapTangentPlane Ω F (σ 2) (σ 1) y at flat
  rw [← rep] at flat
  have order : gapTangentPlane Ω F (σ 2) (σ 1) y=gapTangentPlane Ω F (σ 1) (σ 2) y := by simp [gapTangentPlane,sup_comm]
  have eq := flat.trans (order.trans (S.ruling_page_equation hx ex A rfl near ey (gapFacing_norm _ _)
    (gapFacing_mem (S.flat_chord yb ey (σ 2)).1 _) den.ne'))
  constructor
  · rw [eq]; exact AffineSubspace.self_mem_mk' .. 
  · intro illegal
    have b := congrArg AffineSubspace.direction eq
    simp only [gapRuling,AffineSubspace.direction_mk'] at b
    change gapFlatSpace Ω (F (σ 1)) z=LinearMap.ker (rulingPageForm B (rulingPageSlope B w)) at b
    rw [b,LinearMap.mem_ker] at illegal
    simpa [rulingPageForm,Basis.coord_apply,Basis.repr_self_apply,B] using illegal

end AFEquality.Parabolic

