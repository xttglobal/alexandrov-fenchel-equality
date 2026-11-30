/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.ParabolicWidth
import AFEquality.ParabolicContacts

/-! The tilt bound. The contraction uses two
supporting planes, one on each endpoint ruling. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Filter
open scoped Topology

def xyz (x y z : ℝ) : Space 3 :=
  x • EuclideanSpace.single (0 : Fin 3) 1 +
    y • EuclideanSpace.single (1 : Fin 3) 1 + z • EuclideanSpace.single (2 : Fin 3) 1

@[simp] theorem xyz_first (x y z : ℝ) : xyz x y z 0 = x := by simp [xyz]
@[simp] theorem xyz_second (x y z : ℝ) : xyz x y z 1 = y := by simp [xyz]
@[simp] theorem xyz_third (x y z : ℝ) : xyz x y z 2 = z := by simp [xyz]

def gridPoint (c t : ℝ) := xyz c t (c*t)

/-- The tetrahedron with the four grid corners contains a neighbourhood
of every point of its vertical axis with absolute height less than mR. -/
theorem grid_corners_interior {Z : Set (Space 3)} (cv : Convex ℝ Z) {m R h : ℝ}
    (hm : 0 < m) (hR : 0 < R) (hh : |h| < m*R)
    (ends : ∀ s ∈ ({-m,m} : Set ℝ), ∀ t ∈ ({-R,R} : Set ℝ), gridPoint s t ∈ Z) :
    xyz 0 0 h ∈ interior Z := by
  let S : Fin 4 → ℝ := ![1,1,-1,-1]
  let T : Fin 4 → ℝ := ![1,-1,1,-1]
  let v (i : Fin 4) := gridPoint (S i*m) (T i*R)
  let w (x : Space 3) (i : Fin 4) :=
    (1+S i*x 0/m+T i*x 1/R+S i*T i*x 2/(m*R))/4
  have unit : |h/(m*R)| < 1 := by rwa [abs_div,abs_of_pos (mul_pos hm hR),div_lt_one (mul_pos hm hR)]
  have positive (i : Fin 4) : 0 < w (xyz 0 0 h) i := by
    obtain ⟨lo,hi⟩ := abs_lt.mp unit
    fin_cases i <;> simp [w,S,T,neg_div] <;> linarith
  have near (i : Fin 4) : ∀ᶠ x in 𝓝 (xyz 0 0 h), 0 < w x i := by
    have c : Continuous (fun x => w x i) := by dsimp [w]; fun_prop
    exact (c.tendsto _).eventually_const_lt (positive i)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [eventually_all.mpr near] with x hx
  have sum : ∑ i, w x i = 1 := by simp [Fin.sum_univ_four,w,S,T]; ring
  have bar : ∑ i, w x i • v i = x := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_four,w,v,S,T,gridPoint,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;>
      field_simp [hm.ne',hR.ne'] <;> ring
  rw [← bar]
  apply cv.sum_mem (fun j _ => (hx j).le) sum
  intro j _
  apply ends <;> fin_cases j <;> simp [S,T]

private theorem contraction {l A B X Y : ℝ} (hl : 0 < l) (ha : 0 < A) (hb : 0 < B)
    (gap : A*B < l^2) (x : 0 ≤ X) (y : 0 ≤ Y) (left : l*X ≤ A*Y) (right : l*Y ≤ B*X) :
    X = 0 ∧ Y = 0 := by
  have zero : X = 0 := by
    by_contra nonzero
    have pos := lt_of_le_of_ne x (Ne.symm nonzero)
    nlinarith only [mul_le_mul_of_nonneg_left left hl.le,mul_le_mul_of_nonneg_left right ha.le,
      mul_lt_mul_of_pos_right gap pos]
  refine ⟨zero,?_⟩
  rw [zero,mul_zero] at right
  exact y.antisymm' (nonpos_of_mul_nonpos_right right hl)

/-- The four corners of two supporting rulings have zero height when
the opposite ends of the affine segment give a strict contraction. -/
theorem two_ruling_contraction {Ω : Set (Space 3)} {φ : Space 3 → ℝ}
    {u v R A B : ℝ} (order : u < v) (posA : 0 < A) (posB : 0 < B)
    (gap : A*B < (v-u)^2) (nonneg : ∀ z ∈ Ω, 0 ≤ φ z)
    {p q : Space 3 →L[ℝ] ℝ}
    (uPlus : gridPoint u R ∈ contactSet Ω φ p) (uMinus : gridPoint u (-R) ∈ contactSet Ω φ p)
    (vPlus : gridPoint v R ∈ contactSet Ω φ q) (vMinus : gridPoint v (-R) ∈ contactSet Ω φ q)
    (upper : gridPoint u R-A • xyz 1 0 (-R) ∈ Ω)
    (lower : gridPoint v (-R)+B • xyz 1 0 R ∈ Ω)
    (zeroU : φ (gridPoint u R-A • xyz 1 0 (-R))=0)
    (zeroV : φ (gridPoint v (-R)+B • xyz 1 0 R)=0) :
    φ (gridPoint u R)=0 ∧ φ (gridPoint u (-R))=0 ∧
      φ (gridPoint v R)=0 ∧ φ (gridPoint v (-R))=0 := by
  let X := -q (xyz 1 0 R)
  let Y := p (xyz 1 0 (-R))
  have e₁ := uPlus.2 _ upper
  rw [zeroU,sub_sub_cancel_left,map_neg,map_smul,smul_eq_mul] at e₁
  have e₂ := vMinus.2 _ lower
  rw [zeroV,add_sub_cancel_left,map_smul,smul_eq_mul] at e₂
  have diff (s t r : ℝ) : gridPoint t r-gridPoint s r = (t-s) • xyz 1 0 r := by
    ext j
    fin_cases j <;> simp [gridPoint,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] <;> ring
  have sec₁ := uMinus.2 _ vMinus.1
  have sec₂ := vPlus.2 _ uPlus.1
  rw [diff,map_smul,smul_eq_mul] at sec₁ sec₂
  have lo := nonneg _ uPlus.1
  have hi := nonneg _ vMinus.1
  have lo' := nonneg _ uMinus.1
  have hi' := nonneg _ vPlus.1
  have ua : φ (gridPoint u R) ≤ A*Y := by dsimp [Y]; linarith
  have vb : φ (gridPoint v (-R)) ≤ B*X := by dsimp [X]; linarith
  have x : 0 ≤ X := nonneg_of_mul_nonneg_right (hi.trans vb) posB
  have y : 0 ≤ Y := nonneg_of_mul_nonneg_right (lo.trans ua) posA
  have left : (v-u)*X ≤ A*Y := by
    dsimp only [X,Y] at ua ⊢
    nlinarith only [ua,sec₂,hi']
  have right : (v-u)*Y ≤ B*X := by
    dsimp only [X,Y] at vb ⊢
    nlinarith only [vb,sec₁,lo']
  obtain ⟨zx,zy⟩ := contraction (sub_pos.mpr order) posA posB gap x y left right
  have xq : q (xyz 1 0 R)=0 := neg_eq_zero.mp zx
  change p (xyz 1 0 (-R))=0 at zy
  rw [xq,mul_zero,add_zero] at sec₂
  rw [zy,mul_zero,add_zero] at sec₁
  rw [zx,mul_zero] at vb
  change φ (gridPoint u R) ≤ A*p (xyz 1 0 (-R)) at ua
  rw [zy,mul_zero] at ua
  exact ⟨ua.antisymm lo,(sec₁.trans vb).antisymm lo', (sec₂.trans ua).antisymm hi',vb.antisymm hi⟩

private theorem ruling_support {Ω : Set (Space 3)} (ho : IsOpen Ω) {φ : Space 3 → ℝ}
    (hf : ConvexOn ℝ Ω φ) (c R : ℝ) (plus : gridPoint c R ∈ Ω) (minus : gridPoint c (-R) ∈ Ω)
    (mid : φ (gridPoint c R)+φ (gridPoint c (-R))=2*φ (gridPoint c 0)) :
    ∃ p, gridPoint c R ∈ contactSet Ω φ p ∧ gridPoint c (-R) ∈ contactSet Ω φ p := by
  let v : Fin 2 → Space 3 := ![gridPoint c R,gridPoint c (-R)]
  let w := fun _ : Fin 2 => (1/2 : ℝ)
  have pos (j) : 0 < w j := by norm_num [w]
  have sum : ∑ j, w j=1 := by norm_num [Fin.sum_univ_two,w]
  have vertices (j) : v j ∈ Ω := by fin_cases j <;> first | exact plus | exact minus
  have bar : ∑ j, w j • v j = gridPoint c 0 := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_two,w,v,gridPoint,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;> ring
  have val : ∑ j, w j * φ (v j) = φ (gridPoint c 0) := by
    simp only [Fin.sum_univ_two,w,v,Matrix.cons_val_zero,Matrix.cons_val_one]
    linarith
  have inside : gridPoint c 0 ∈ Ω := bar ▸ hf.1.sum_mem (fun j _ => (pos j).le) sum (fun j _ => vertices j)
  obtain ⟨p,hp⟩ := subgradOn_nonempty ho hf inside
  have active := contact_vertices_of_affine_combination (show gridPoint c 0 ∈ contactSet Ω φ p from ⟨inside,hp⟩)
    v vertices w pos sum bar val
  exact ⟨p,active 0,active 1⟩

/-- The normalized positive-height case. Convexity and affinity on the
given rulings force the whole neighbourhood to be flat if the tilt exceeds
the stated bound. -/
theorem normalized_tilt_inequality {Ω : Set (Space 3)} (ho : IsOpen Ω) {φ : Space 3 → ℝ}
    (hf : ConvexOn ℝ Ω φ) {R k a β : ℝ} (hR : 0 < R) (hk : 0 < k)
    (nonneg : ∀ z ∈ Ω, 0 ≤ φ z)
    (line : ∀ τ ∈ Icc (-R) R, xyz (-a*τ) τ (k+β*τ) ∈ Ω ∧ φ (xyz (-a*τ) τ (k+β*τ))=0)
    (ruled : ∀ c ∈ Icc (-(|a| *R)) (|a| *R), gridPoint c R ∈ Ω ∧ gridPoint c (-R) ∈ Ω ∧
      φ (gridPoint c R)+φ (gridPoint c (-R))=2*φ (gridPoint c 0))
    (noFlat : xyz 0 0 k ∉ interior {z ∈ Ω | φ z=0}) : R^2*a ≤ 3*k+R*|β| := by
  by_contra! big
  let D := a*R
  let h := k/R
  have hpos : 0 < h := div_pos hk hR
  have prod : h*R=k := div_mul_cancel₀ _ hR.ne'
  have large : 3*h+|β| < D := by
    apply lt_of_mul_lt_mul_right (a := R) _ hR.le
    dsimp only [D]
    nlinarith only [prod,big]
  have ap : 0 < a := by by_contra! low; exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg low hR.le)) (show 0 < D by linarith [abs_nonneg β])
  let u := (-D+h+β)/2
  let v := (D-h+β)/2
  let A := D+u
  let B := D-v
  have bounds : h < -u ∧ h < v ∧ 0 < A ∧ 0 < B ∧ A < v-u ∧ B < v-u := by
    dsimp [A,B,u,v]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [large,hpos,le_abs_self β,neg_le_abs β]
  obtain ⟨u0,v0,pa,pb,ua,vb⟩ := bounds
  have ord : u < v := by linarith
  have range : u ∈ Icc (-(|a| *R)) (|a| *R) ∧ v ∈ Icc (-(|a| *R)) (|a| *R) := by
    rw [abs_of_pos ap]
    change (-D ≤ u ∧ u ≤ D) ∧ (-D ≤ v ∧ v ≤ D)
    dsimp only [A] at pa
    dsimp only [B] at pb
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  obtain ⟨up,um,me⟩ := ruled u range.1
  obtain ⟨vp,vm,me'⟩ := ruled v range.2
  obtain ⟨p,pu,mu⟩ := ruling_support ho hf u R up um me
  obtain ⟨q,pv,mv⟩ := ruling_support ho hf v R vp vm me'
  have upper : gridPoint u R-A • xyz 1 0 (-R) = xyz (-a*R) R (k+β*R) := by
    ext j
    fin_cases j <;> simp [gridPoint,A,u,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] <;> dsimp [D] <;> nlinarith only [prod]
  have lower : gridPoint v (-R)+B • xyz 1 0 R = xyz (-a*(-R)) (-R) (k+β*(-R)) := by
    ext j
    fin_cases j <;> simp [gridPoint,B,v,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;> dsimp [D] <;> nlinarith only [prod]
  have lp := line R ⟨by linarith,le_rfl⟩
  have lm := line (-R) ⟨le_rfl,by linarith⟩
  have gap : A*B < (v-u)^2 := by rw [sq]; exact mul_lt_mul ua vb.le pb (sub_pos.mpr ord).le
  obtain ⟨z₁,z₂,z₃,z₄⟩ := two_ruling_contraction ord pa pb gap nonneg pu mu pv mv
    (upper.symm ▸ lp.1) (lower.symm ▸ lm.1) (upper.symm ▸ lp.2) (lower.symm ▸ lm.2)
  let Z := {x ∈ Ω | φ x=0}
  have cv : Convex ℝ Z := by
    intro x hx y hy s t hs ht sum
    have mem := hf.1 hx.1 hy.1 hs ht sum
    refine ⟨mem,(nonneg _ mem).antisymm' ?_⟩
    simpa [hx.2,hy.2] using hf.2 hx.1 hy.1 hs ht sum
  have row (c t : ℝ) (hc : c ∈ Icc u v) (hu : gridPoint u t ∈ Z) (hv : gridPoint v t ∈ Z) : gridPoint c t ∈ Z := by
    rw [← segment_eq_Icc ord.le] at hc
    obtain ⟨s,r,hs,hr,sum,eq⟩ := hc
    change s*u+r*v=c at eq
    convert cv hu hv hs hr sum using 1
    ext j
    fin_cases j <;> simp [gridPoint,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;>
      nlinarith only [eq,congrArg (fun z : ℝ => z*t) sum,congrArg (fun z : ℝ => z*t) eq]
  let m := min (-u) v
  have mh : h < m := lt_min u0 v0
  apply noFlat (grid_corners_interior cv (hpos.trans mh) hR ?_ ?_)
  · rw [abs_of_pos hk,← prod]
    exact mul_lt_mul_of_pos_right mh hR
  · intro s hs t ht
    have inS : s ∈ Icc u v := by
      have l : m ≤ -u := min_le_left ..; have r : m ≤ v := min_le_right ..
      have mp : 0 < m := hpos.trans mh
      rcases mem_insert_iff.mp hs with eq | eq
      · rw [eq]; constructor <;> linarith
      · rw [mem_singleton_iff.mp eq]; constructor <;> linarith
    rcases ht with rfl | e
    · exact row s (-R) inS ⟨um,z₂⟩ ⟨vm,z₄⟩
    · rw [Set.mem_singleton_iff.mp e]
      exact row s R inS ⟨up,z₁⟩ ⟨vp,z₃⟩

/-- A positive quadratic on the entire unit interval obeys the sharp
coefficient estimates needed in 32.55–56 once the geometric tilt
inequality is known. -/
theorem quadratic_tilt_bounds {k a b : ℝ} (hk : 0 < k)
    (positive : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < k+b*t+a*t^2) (cap : a ≤ 3*k+|b|) :
    |a| ≤ 9*k ∧ |b| < 10*k := by
  have ends : |b| < k+a := by
    apply abs_lt.mpr
    have p := positive 1 (by norm_num)
    have q := positive (-1) (by norm_num)
    constructor <;> linarith
  have high : a ≤ 9*k := by
    by_contra! big
    have pa : 0 < a := by linarith
    by_cases mid : |b| ≤ 2*a
    · have inside : -b/(2*a) ∈ Icc (-1:ℝ) 1 := by
        obtain ⟨lo,hi⟩ := abs_le.mp mid
        constructor
        · apply (le_div_iff₀ (by positivity)).mpr; linarith
        · apply (div_le_iff₀ (by positivity)).mpr; linarith
      have val := positive _ inside
      have ds : k+b*(-b/(2*a))+a*(-b/(2*a))^2=(4*a*k-b^2)/(4*a) := by field_simp; ring
      rw [ds] at val
      have disc := (div_pos_iff_of_pos_right (show 0 < 4*a by positivity)).mp val
      have sq := mul_self_le_mul_self (show 0 ≤ a-3*k by linarith) (show a-3*k ≤ |b| by linarith)
      rw [abs_mul_abs_self] at sq
      nlinarith only [sq,disc,mul_pos (show 0 < a-k by linarith) (show 0 < a-9*k by linarith)]
    · have low : 2*a < |b| := lt_of_not_ge mid
      linarith
  exact ⟨abs_le.mpr ⟨by linarith [abs_nonneg b],high⟩,by linarith⟩

theorem normalized_tilt_bounds {R k a β : ℝ} (hR : 0 < R) (hk : 0 < k)
    (positive : ∀ τ ∈ Icc (-R) R, 0 < k+β*τ+a*τ^2) (cap : R^2*a ≤ 3*k+R*|β|) :
    |a| ≤ 9*k/R^2 ∧ |β| < 10*k/R := by
  have e (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : R*t ∈ Icc (-R) R := by
    constructor
    · simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left ht.1 hR.le
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hR.le
  obtain ⟨ha,hb⟩ := quadratic_tilt_bounds (a := R^2*a) (b := R*β) hk
    (fun t ht => by convert positive (R*t) (e t ht) using 1 <;> ring)
    (by rwa [abs_mul,abs_of_pos hR])
  rw [abs_mul,abs_of_nonneg (sq_nonneg R),mul_comm] at ha
  rw [abs_mul,abs_of_pos hR,mul_comm] at hb
  exact ⟨(le_div_iff₀ (sq_pos_of_pos hR)).mpr ha,(lt_div_iff₀ hR).mpr hb⟩

end AFEquality.Parabolic
