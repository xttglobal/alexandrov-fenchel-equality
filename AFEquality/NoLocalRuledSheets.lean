/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.NoCenteredSheets
import AFEquality.SheetRecenter

/-! The sheet obstruction with a freely marked point and either side of the graph. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter Metric Extrusion RuledQuadric
open scoped Topology

/-- The no-sheets theorem on an arbitrary open neighborhood of a marked
point of the parabolic piece. Either common sign of the sheets is allowed. -/
theorem no_local_ruled_sheets {Ω A P N : Set (Space 3)} (op : IsOpen Ω)
    (oa : IsOpen A) (ca : IsCompact (closure A)) (ao : closure A⊆Ω)
    (on : IsOpen N) (na : N⊆A) {F : Fin 3 → Space 3 → ℝ} (cv : ∀ j, ConvexOn ℝ Ω (F j))
    (zero : mixedMongeAmpereMass Ω A F=0) (piece : RuledPiece Ω P F)
    (adapt : ∀ x∈N, height x=0 → x∈P) {p q : ℝ} (marked : gridPoint p q∈N)
    {η : ℕ → ℝ × ℝ → ℝ} {e K : ℝ} (sg : e=1 ∨ e= -1) (sheet : LocalRuledSheets N (F 1) e η K) : False := by
  let T := sheetShift p q e sg
  let M := affineHomogeneous T
  have ch (x : Space 3) : chart M x=T x := by simp [M,chart,weight]
  have wt (x : Space 3) : weight M x=1 := by simp [M,weight]
  have pos (x : Space 3) : x∈domain M := by change 0<weight M x; simp [wt]
  have der (x d : Space 3) : tangent M x d=T.linear d := by simp [tangent,M,affineHomogeneous]
  have center : T 0=gridPoint p q := by simp [T,sheetShift_apply,gridPoint]
  have near := (sheetShift_continuous sg (a:=p) (b:=q)).tendsto 0
  obtain ⟨r,rp,inside⟩ := Metric.mem_nhds_iff.mp (near (center.symm ▸ on.mem_nhds marked))
  let V := ball (0:Space 3) r
  let D := ball (0:Space 3) (r/2)
  let Q := {x∈V | height x=0}
  let G (j : Fin 3) := perspective M (F j)
  have intoN : MapsTo (chart M) V N := fun x hx => ch x ▸ inside hx
  have into := intoN.mono_right (na.trans (subset_closure.trans ao))
  have cl : closure D⊆V := closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self rp))
  have dv : D⊆V := subset_closure.trans cl
  have compact : IsCompact (closure D) :=
    (isCompact_closedBall (0:Space 3) (r/2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have pc {x : Space 3} (hx : x∈Q) : chart M x∈P := adapt _ (intoN hx.1) (by
    rw [ch,sheetShift_height,hx.2,mul_zero])
  have normalized : RuledPiece V Q G := by
    refine ⟨fun _ h => h.1,fun _ h => h.2,fun x hx => ?_,fun j x hx d => ?_⟩
    · exact (extreme_perspective_iff M isOpen_ball op (convex_ball ..) (cv 0).1 (fun x _ => pos x)
        into hx.1 F cv).mpr (piece.extreme _ (pc hx))
    · exact (flat_perspective_iff M isOpen_ball op (convex_ball ..) (fun x _ => pos x) into hx.1 (cv j) d).trans
        ((piece.ruling j _ (pc hx) _).trans (by rw [der,ch]; exact sheetShift_ruling sg j x d))
  have eq (j : Fin 3) : G j=F j ∘ T := funext fun x => by simp [G,perspective,wt,ch]
  have shrunk : LocalRuledSheets D (G 1) 1 (fun n z => e*η n (p+z.1,q+e*z.2)) K := by
    rw [eq]
    exact sheet.shift sg (fun x hx => inside (dv hx))
  obtain ⟨w,wp,grid⟩ := grid_square isOpen_ball (mem_ball_self (half_pos rp) : (0:Space 3)∈D)
  apply no_centered_positive_sheets isOpen_ball isOpen_ball compact cl isOpen_ball (convex_ball ..) Subset.rfl
    (fun j => convexOn_perspective M (convex_ball ..) (fun x _ => pos x) into (cv j))
    (perspective_null M op isOpen_ball oa isOpen_ball (convex_ball ..) ca ao ⟨_,na marked⟩ dv (fun x _ => pos x)
      into (intoN.mono_left dv |>.mono_right na) F cv zero) normalized (fun x hx hz => ⟨dv hx,hz⟩)
    (L:=w/2) (a:=w/8) (by positivity) (by positivity) _ shrunk
  intro s hs t ht
  apply grid <;> rw [abs_lt] <;> constructor <;> linarith [hs.1,hs.2,ht.1,ht.2]

end AFEquality.Parabolic

