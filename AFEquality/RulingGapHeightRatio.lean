/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AFEquality.RulingGapStripPolynomial
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Compactness of the nine coefficients on a ruled graph. After a
subsequence, any strip height comparable to this polynomial admits one
open window on which its size controls its size on the entire rectangle. -/

noncomputable section
namespace AFEquality.Parabolic
open Set Metric Filter
open scoped Topology

abbrev BiquadraticCoefficients := Fin 3 → Fin 3 → ℝ

private def quadraticRow (p : Fin 3 → ℝ) (x : ℝ) := p 2*x^2+p 1*x+p 0

def biquadratic (P : BiquadraticCoefficients) (x : ℝ × ℝ) :=
  quadraticRow (fun i => quadraticRow (P i) x.2) x.1

theorem biquadratic_smul (k : ℝ) (P : BiquadraticCoefficients) (x : ℝ×ℝ) :
    biquadratic (k • P) x = k * biquadratic P x := by
  dsimp [biquadratic,quadraticRow]
  ring

private theorem continuous_biquadratic : Continuous (fun z : BiquadraticCoefficients × (ℝ×ℝ) => biquadratic z.1 z.2) := by
  unfold biquadratic quadraticRow
  fun_prop

private theorem nonzero_on_rectangle {P : BiquadraticCoefficients} (ne : P≠0)
    {u v l h : ℝ} (uv : u<v) (lh : l<h) :
    ∃ z ∈ Ioo u v ×ˢ Ioo l h, biquadratic P z ≠ 0 := by
  by_contra! zeros
  have yconst (y) (hy : y ∈ Ioo l h) :=
    quadratic_coefficients_zero_on_open_interval (a:=quadraticRow (P 2) y)
      (b:=quadraticRow (P 1) y) (c:=quadraticRow (P 0) y) uv
      (fun s hs => zeros (s,y) ⟨hs,hy⟩)
  have row (i : Fin 3) (y) (hy : y ∈ Ioo l h) : quadraticRow (P i) y=0 := by
    fin_cases i
    · exact (yconst y hy).2.2
    · exact (yconst y hy).2.1
    · exact (yconst y hy).1
  apply ne
  funext i j
  obtain ⟨a,b,c⟩ := quadratic_coefficients_zero_on_open_interval lh (row i)
  change P i j=0
  fin_cases j <;> first | exact a | exact b | exact c

/-- The global-to-local strip-height ratio. The constants
in the two-sided comparison come from the vertical derivative.
The output controls every pair of points and therefore the supremum-to-
infimum ratio, even when the heights themselves tend to zero. -/
theorem strip_height_ratio_of_biquadratic {K : Set (ℝ×ℝ)} (compact : IsCompact K)
    {u v l h : ℝ} (uv : u<v) (lh : l<h) (rectangle : Ioo u v ×ˢ Ioo l h ⊆ K)
    (P : ℕ → BiquadraticCoefficients) (nz : ∀ n, P n≠0) (η : ℕ → (ℝ×ℝ) → ℝ)
    {m M : ℝ} (mpos : 0<m) (Mpos : 0<M)
    (compare : ∀ n x, x ∈ K → m*|η n x| ≤ |biquadratic (P n) x| ∧ |biquadratic (P n) x| ≤ M*|η n x|) :
    ∃ (k : ℕ → ℕ) (p : ℝ×ℝ) (r L : ℝ), StrictMono k ∧ 0<r ∧ 0<L ∧
      ball p r ⊆ Ioo u v ×ˢ Ioo l h ∧
      ∀ᶠ n in atTop, ∀ x ∈ K, ∀ z ∈ ball p r, |η (k n) x| ≤ L*|η (k n) z| := by
  let Q := fun n => ‖P n‖⁻¹ • P n
  have normPos (n) : 0 < ‖P n‖ := norm_pos_iff.mpr (nz n)
  have unit (n) : Q n ∈ sphere (0 : BiquadraticCoefficients) 1 := by
    rw [mem_sphere_zero_iff_norm]
    dsimp only [Q]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (normPos n)),inv_mul_cancel₀ (normPos n).ne']
  obtain ⟨q,qu,k,mk,cv⟩ := (isCompact_sphere (0 : BiquadraticCoefficients) 1).tendsto_subseq unit
  have nonzero : q≠0 := by intro e; simpa [e] using mem_sphere_zero_iff_norm.mp qu
  obtain ⟨p,pRect,hit⟩ := nonzero_on_rectangle nonzero uv lh
  let a := |biquadratic q p|/2
  have aPos : 0<a := half_pos (abs_pos.mpr hit)
  let S := {w : BiquadraticCoefficients × (ℝ×ℝ) | a < |biquadratic w.1 w.2|}
  have sop : IsOpen S := isOpen_lt continuous_const continuous_biquadratic.abs
  have member : (q,p) ∈ S := by change a < |biquadratic q p|; dsimp [a]; linarith [abs_pos.mpr hit]
  obtain ⟨d,dp,keep⟩ := Metric.isOpen_iff.mp sop _ member
  obtain ⟨r,rp,rect⟩ := Metric.isOpen_iff.mp (isOpen_Ioo.prod isOpen_Ioo) _ pRect
  let radius := min r d
  let all := sphere (0 : BiquadraticCoefficients) 1 ×ˢ K
  have ca : IsCompact all := (isCompact_sphere _ _).prod compact
  obtain ⟨t,_,bound⟩ := ca.exists_isMaxOn (show all.Nonempty from ⟨(q,p),qu,rectangle pRect⟩)
    continuous_biquadratic.abs.continuousOn
  let U := max 1 |biquadratic t.1 t.2|
  have Upos : 0 < U := zero_lt_one.trans_le (le_max_left _ _)
  have scaled (n z) : |biquadratic (P n) z| = ‖P n‖*|biquadratic (Q n) z| := by
    rw [show biquadratic (Q n) z = _ from biquadratic_smul _ _ _,abs_mul,abs_of_pos (inv_pos.mpr (normPos n)),
      ← mul_assoc,mul_inv_cancel₀ (normPos n).ne',one_mul]
  have smallBall : ball p radius ⊆ Ioo u v ×ˢ Ioo l h := (ball_subset_ball (min_le_left r d)).trans rect
  refine ⟨k,p,radius,(U/m)*(M/a),mk,lt_min rp dp,mul_pos (div_pos Upos mpos) (div_pos Mpos aPos),smallBall,?_⟩
  filter_upwards [cv (ball_mem_nhds q dp)] with n near
  intro x xk z zin
  have zd := (mem_ball.mp zin).trans_le (min_le_right r d)
  have qd := mem_ball.mp near
  have lower : a ≤ |biquadratic (Q (k n)) z| := (keep (show (Q (k n),z) ∈ ball (q,p) d from
    mem_ball.mpr (by rw [Prod.dist_eq]; exact max_lt qd zd))).le
  have upper : |biquadratic (Q (k n)) x| ≤ U :=
    (bound (show (Q (k n),x) ∈ all from ⟨unit _,xk⟩)).trans (le_max_right _ _)
  have compareX := (compare (k n) x xk).1
  have compareZ := (compare (k n) z (rectangle (smallBall zin))).2
  rw [scaled] at compareX compareZ
  have left : |η (k n) x| ≤ (U/m)*‖P (k n)‖ := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ mpos).mpr
    nlinarith only [compareX,mul_le_mul_of_nonneg_left upper (normPos (k n)).le]
  have right : ‖P (k n)‖ ≤ (M/a)*|η (k n) z| := by
    have part := (mul_le_mul_of_nonneg_left lower (normPos (k n)).le).trans compareZ
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ aPos).mpr part
  calc |η (k n) x| ≤ (U/m)*‖P (k n)‖ := left
       _ ≤ (U/m)*((M/a)*|η (k n) z|) := mul_le_mul_of_nonneg_left right (div_pos Upos mpos).le
       _ = _ := by ring

def graphRestrictionCoefficients (c : Fin 10 → ℝ) : BiquadraticCoefficients :=
  ![![c 0,c 2,c 7], ![c 1,c 3+c 5,c 8], ![c 4,c 6,c 9]]

theorem biquadratic_graph_restriction (c : Fin 10 → ℝ) (z : ℝ×ℝ) :
    biquadratic (graphRestrictionCoefficients c) z = affineQuadratic c (gridPoint z.1 z.2) := by
  simp [biquadratic,quadraticRow,graphRestrictionCoefficients,affineQuadratic,gridPoint]
  ring

/-- The strip-height ratio directly for zeros of the quadrics.
The uniform bounds on the vertical multiplier are obtained by coefficient
convergence to a nonzero multiple of the defining height. -/
theorem strip_height_ratio_of_quadratic_graph {K : Set (ℝ×ℝ)} (compact : IsCompact K)
    {u v l h : ℝ} (uv : u<v) (lh : l<h) (rectangle : Ioo u v ×ˢ Ioo l h ⊆ K)
    (c : ℕ → Fin 10 → ℝ) (η : ℕ → (ℝ×ℝ) → ℝ) (nonzero : ∀ n z, z ∈ K → η n z ≠ 0)
    (root : ∀ n z, z ∈ K → affineQuadratic (c n) (xyz z.1 z.2 (z.1*z.2+η n z))=0)
    {m M : ℝ} (mpos : 0<m) (Mpos : 0<M)
    (transverse : ∀ n z, z ∈ K → |verticalCoefficient (c n) z.1 z.2+η n z*c n 9| ∈ Icc m M) :
    ∃ (k : ℕ → ℕ) (p : ℝ×ℝ) (r L : ℝ), StrictMono k ∧ 0<r ∧ 0<L ∧
      ball p r ⊆ Ioo u v ×ˢ Ioo l h ∧
      ∀ᶠ n in atTop, ∀ x ∈ K, ∀ z ∈ ball p r, |η (k n) x| ≤ L*|η (k n) z| := by
  let P := fun n => graphRestrictionCoefficients (c n)
  have compare (n x) (hx : x ∈ K) : m*|η n x| ≤ |biquadratic (P n) x| ∧
      |biquadratic (P n) x| ≤ M*|η n x| := by
    have eqn := root n x hx
    rw [vertical_quadratic_expansion] at eqn
    have eq : biquadratic (P n) x = -(verticalCoefficient (c n) x.1 x.2 + η n x*c n 9)*η n x := by
      rw [show biquadratic (P n) x = _ from biquadratic_graph_restriction _ _]
      nlinarith only [eqn]
    rw [eq,abs_mul,abs_neg]
    exact ⟨mul_le_mul_of_nonneg_right (transverse n x hx).1 (abs_nonneg _),
      mul_le_mul_of_nonneg_right (transverse n x hx).2 (abs_nonneg _)⟩
  apply strip_height_ratio_of_biquadratic compact uv lh rectangle P _ η mpos Mpos compare
  intro n zero
  obtain ⟨s,s₁,s₂⟩ := exists_between uv
  obtain ⟨t,t₁,t₂⟩ := exists_between lh
  have ink := rectangle (show (s,t) ∈ Ioo u v ×ˢ Ioo l h from ⟨⟨s₁,s₂⟩,t₁,t₂⟩)
  have low := (compare n _ ink).1
  rw [zero] at low
  have evaluate : biquadratic 0 (s,t) = 0 := by simp [biquadratic,quadraticRow]
  rw [evaluate,abs_zero] at low
  exact (not_lt_of_ge low) (mul_pos mpos (abs_pos.mpr (nonzero n _ ink)))

/-- For a sequence of quadrics converging to a nonzero equation of the
ruled graph, the vertical multipliers are uniformly bounded above and
away from zero on the whole compact window. -/
theorem uniform_vertical_multipliers {K : Set (ℝ×ℝ)} (compact : IsCompact K)
    {c : ℕ → Fin 10 → ℝ} {q : Fin 10 → ℝ} (cv : Tendsto c atTop (𝓝 q)) (nonzero : q≠0)
    {u v l h : ℝ} (uv : u<v) (lh : l<h) (vanish : ∀ s ∈ Ioo u v, ∀ t ∈ Ioo l h, affineQuadratic q (gridPoint s t)=0)
    {η : ℕ → (ℝ×ℝ) → ℝ} (small : ∀ᶠ n in atTop, ∀ z ∈ K, |η n z| ≤ 1) :
    ∃ m M : ℝ, 0<m ∧ 0<M ∧ ∀ᶠ n in atTop, ∀ z ∈ K,
      |verticalCoefficient (c n) z.1 z.2+η n z*c n 9| ∈ Icc m M := by
  let S := K ×ˢ Icc (-1 : ℝ) 1
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (compact.prod isCompact_Icc)
  let g (C : Fin 10 → ℝ) (w : S) := verticalCoefficient C w.val.1.1 w.val.1.2+w.val.2*C 9
  have cg : Continuous ↿g := by unfold g verticalCoefficient; fun_prop
  have qnz := (quadratic_on_ruled_patch_is_height nonzero uv lh vanish).1
  obtain ⟨_,_,_,_,_,q₆,_,q₈,q₉⟩ := quadric_coefficients_of_graph_patch uv lh vanish
  have constant (w : S) : g q w=q 3 := by simp [g,verticalCoefficient,q₆,q₈,q₉]
  have positive : 0 < |q 3|/2 := half_pos (abs_pos.mpr qnz)
  have uniform := cv (Metric.tendstoUniformly_iff.mp (Continuous.tendstoUniformly g cg q) _ positive)
  refine ⟨|q 3|/2,2*|q 3|,positive,by positivity,?_⟩
  filter_upwards [uniform,small] with n good low
  intro z zk
  let w : S := ⟨(z,η n z),zk,abs_le.mp (low z zk)⟩
  have error := good w
  rw [constant,Real.dist_eq] at error
  change |g (c n) w| ∈ Icc (|q 3|/2) (2*|q 3|)
  have lower := norm_sub_norm_le (q 3) (g (c n) w)
  have upper := norm_sub_norm_le (g (c n) w) (q 3)
  simp only [Real.norm_eq_abs] at lower upper
  rw [abs_sub_comm (g (c n) w)] at upper
  constructor <;> linarith

/-- The height-ratio part of the strip construction, for the convergent
quadrics and their nowhere-zero graph sheets. The vertical
transversality needed for comparison is deduced from coefficient
convergence. -/
theorem strip_height_ratio_of_converging_quadrics {K : Set (ℝ×ℝ)} (compact : IsCompact K)
    {u v l h : ℝ} (uv : u<v) (lh : l<h) (rectangle : Ioo u v ×ˢ Ioo l h ⊆ K)
    {c : ℕ → Fin 10 → ℝ} {q : Fin 10 → ℝ} (cv : Tendsto c atTop (𝓝 q)) (nonzero : q≠0)
    (vanish : ∀ s ∈ Ioo u v, ∀ t ∈ Ioo l h, affineQuadratic q (gridPoint s t)=0)
    {η : ℕ → (ℝ×ℝ) → ℝ} (small : ∀ᶠ n in atTop, ∀ z ∈ K, |η n z| ≤ 1)
    (nz : ∀ n z, z ∈ K → η n z ≠ 0)
    (root : ∀ n z, z ∈ K → affineQuadratic (c n) (xyz z.1 z.2 (z.1*z.2+η n z))=0) :
    ∃ (k : ℕ → ℕ) (p : ℝ×ℝ) (r L : ℝ), StrictMono k ∧ 0<r ∧ 0<L ∧
      ball p r ⊆ Ioo u v ×ˢ Ioo l h ∧
      ∀ᶠ n in atTop, ∀ x ∈ K, ∀ z ∈ ball p r, |η (k n) x| ≤ L*|η (k n) z| := by
  obtain ⟨m,M,mp,Mp,event⟩ := uniform_vertical_multipliers compact cv nonzero uv lh vanish small
  obtain ⟨N,tail⟩ := eventually_atTop.mp event
  obtain ⟨k,p,r,L,mk,h₁,h₂,inside,bound⟩ := strip_height_ratio_of_quadratic_graph compact uv lh rectangle
    (fun n => c (N+n)) (fun n => η (N+n)) (fun n => nz _) (fun n => root _) mp Mp
    (fun n => tail (N+n) (Nat.le_add_right N n))
  exact ⟨fun n => N+k n,p,r,L,fun _ _ lt => Nat.add_lt_add_left (mk lt) N,h₁,h₂,inside,bound⟩

/-- The height ratio needs only nonzero quadrics containing the graphs,
nowhere-zero heights, and their uniform convergence to the piece. The
coefficient limit and its identification are both obtained in the proof. -/
theorem strip_height_ratio_for_quadrics {K : Set (ℝ×ℝ)} (compact : IsCompact K)
    {u v l h : ℝ} (uv : u<v) (lh : l<h) (rectangle : Ioo u v ×ˢ Ioo l h ⊆ K)
    (c : ℕ → Fin 10 → ℝ) (poly : ∀ n, c n≠0) (η : ℕ → (ℝ×ℝ) → ℝ)
    (small : TendstoUniformlyOn η (fun _ => 0) atTop K) (nz : ∀ n z, z ∈ K → η n z≠0)
    (root : ∀ n z, z ∈ K → affineQuadratic (c n) (xyz z.1 z.2 (z.1*z.2+η n z))=0) :
    ∃ (k : ℕ → ℕ) (p : ℝ×ℝ) (r L : ℝ), StrictMono k ∧ 0<r ∧ 0<L ∧
      ball p r ⊆ Ioo u v ×ˢ Ioo l h ∧
      ∀ᶠ n in atTop, ∀ x ∈ K, ∀ z ∈ ball p r, |η (k n) x| ≤ L*|η (k n) z| := by
  let Q (n : ℕ) := ‖c n‖⁻¹ • c n
  have unit (n) : Q n ∈ sphere (0 : Fin 10 → ℝ) 1 := by
    have pos := norm_pos_iff.mpr (poly n)
    rw [mem_sphere_zero_iff_norm]
    dsimp only [Q]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
  obtain ⟨q,qu,k,mk,cv⟩ := (isCompact_sphere (0 : Fin 10 → ℝ) 1).tendsto_subseq unit
  have qnz : q≠0 := by intro eq; simpa [eq] using mem_sphere_zero_iff_norm.mp qu
  have normRoot (n z) (zk : z ∈ K) : affineQuadratic (Q (k n)) (xyz z.1 z.2 (z.1*z.2+η (k n) z))=0 := by
    let X := xyz z.1 z.2 (z.1*z.2+η (k n) z)
    have linear : affineQuadratic (Q (k n)) X = ‖c (k n)‖⁻¹*affineQuadratic (c (k n)) X := by
      dsimp [Q,affineQuadratic]; ring
    exact linear.trans (by rw [show affineQuadratic (c (k n)) X=0 from root _ z zk,mul_zero])
  have vanish (s) (si : s ∈ Ioo u v) (t) (ti : t ∈ Ioo l h) : affineQuadratic q (gridPoint s t) = 0 := by
    have zk := rectangle (show (s,t) ∈ Ioo u v ×ˢ Ioo l h from ⟨si,ti⟩)
    have ca : Continuous (fun p : (Fin 10 → ℝ) × ℝ => affineQuadratic p.1 (xyz s t (s*t+p.2))) := by
      simp only [affineQuadratic,xyz_first,xyz_second,xyz_third]
      fun_prop
    have ch : Tendsto (fun n => η (k n) (s,t)) atTop (𝓝 0) := (small.tendsto_at zk).comp mk.tendsto_atTop
    have limit := (ca.tendsto (q,0)).comp (cv.prodMk_nhds ch)
    change Tendsto (fun n => affineQuadratic (Q (k n)) (xyz s t (s*t+η (k n) (s,t)))) atTop
      (𝓝 (affineQuadratic q (xyz s t (s*t+0)))) at limit
    apply tendsto_nhds_unique_of_eventuallyEq (l:=atTop (α:=ℕ)) ?_ tendsto_const_nhds (Eventually.of_forall (fun n => normRoot n (s,t) zk))
    simpa only [Function.comp_apply,add_zero,gridPoint] using limit
  have bounds : ∀ᶠ n in atTop, ∀ z ∈ K, |η (k n) z| ≤ 1 := by
    filter_upwards [mk.tendsto_atTop (Metric.tendstoUniformlyOn_iff.mp small 1 zero_lt_one)] with n h₁ z zk
    simpa only [Real.dist_eq,zero_sub,abs_neg] using (h₁ z zk).le
  obtain ⟨j,p,r,L,mj,h₁,h₂,inside,bound⟩ := strip_height_ratio_of_converging_quadrics compact uv lh rectangle cv qnz
    vanish bounds (fun n => nz (k n)) normRoot
  exact ⟨k ∘ j,p,r,L,mk.comp mj,h₁,h₂,inside,bound⟩

/-- A Euclidean disc in the two horizontal coordinates. -/
def coordinateDisc (p : ℝ×ℝ) (r : ℝ) : Set (ℝ×ℝ) :=
  {z | (z.1-p.1)^2+(z.2-p.2)^2<r^2}

theorem coordinateDisc_subset_ball (p : ℝ×ℝ) {r : ℝ} (pos : 0<r) :
    coordinateDisc p r ⊆ ball p r := by
  intro z inside
  change (z.1-p.1)^2+(z.2-p.2)^2<r^2 at inside
  apply mem_ball.mpr
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff]
  exact ⟨abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (z.2-p.2)]) pos.le,
    abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (z.1-p.1)]) pos.le⟩

/-- The height-ratio bound with the closed disc inside the rectangle: the supremum
of the heights over the strip is controlled by their infimum over the disc. -/
theorem strip_supremum_le_disc_infimum {K : Set (ℝ×ℝ)} (compact : IsCompact K)
    {u v l h : ℝ} (uv : u<v) (lh : l<h) (rectangle : Ioo u v ×ˢ Ioo l h ⊆ K)
    (c : ℕ → Fin 10 → ℝ) (poly : ∀ n, c n≠0) (η : ℕ → (ℝ×ℝ) → ℝ)
    (small : TendstoUniformlyOn η (fun _ => 0) atTop K) (nz : ∀ n z, z ∈ K → η n z≠0)
    (root : ∀ n z, z ∈ K → affineQuadratic (c n) (xyz z.1 z.2 (z.1*z.2+η n z))=0) :
    ∃ (k : ℕ → ℕ) (p : ℝ×ℝ) (r L : ℝ), StrictMono k ∧ 0<r ∧ 1≤L ∧
      closure (coordinateDisc p r) ⊆ interior K ∧ ∀ᶠ n in atTop,
      sSup ((fun x => |η (k n) x|) '' K) ≤ L*sInf ((fun x => |η (k n) x|) '' coordinateDisc p r) := by
  obtain ⟨k,p,r,L,mk,rp,lp,rect,ratio⟩ :=
    strip_height_ratio_for_quadrics compact uv lh rectangle c poly η small nz root
  have cover : closedBall p (r/2) ⊆ ball p r := closedBall_subset_ball (half_lt_self rp)
  have disc := coordinateDisc_subset_ball p (half_pos rp)
  have center : p ∈ coordinateDisc p (r/2) := by simp [coordinateDisc,sq_pos_of_pos (half_pos rp)]
  have centerK := rectangle (rect (cover (ball_subset_closedBall (disc center))))
  let M := max 1 L
  have one : 1≤M := le_max_left _ _
  have mp : 0<M := zero_lt_one.trans_le one
  refine ⟨k,p,r/2,M,mk,half_pos rp,one,
    (closure_mono disc).trans (closure_ball_subset_closedBall.trans
      (cover.trans (rect.trans (interior_maximal rectangle (isOpen_Ioo.prod isOpen_Ioo))))),?_⟩
  filter_upwards [ratio] with n bound
  let f := fun x => |η (k n) x|
  have imageK : (f '' K).Nonempty := ⟨f p,mem_image_of_mem f centerK⟩
  have imageB : (f '' coordinateDisc p (r/2)).Nonempty := ⟨f p,mem_image_of_mem f center⟩
  have compare (z) (hz : z ∈ coordinateDisc p (r/2)) : sSup (f '' K) ≤ M*f z := by
    apply csSup_le imageK
    rintro _ ⟨x,hx,rfl⟩
    exact (bound x hx z (cover (ball_subset_closedBall (disc hz)))).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 L) (abs_nonneg _))
  have low : sSup (f '' K)/M ≤ sInf (f '' coordinateDisc p (r/2)) := by
    apply le_csInf imageB
    rintro _ ⟨z,hz,rfl⟩
    exact (div_le_iff₀ mp).mpr ((compare z hz).trans_eq (mul_comm _ _))
  exact ((div_le_iff₀ mp).mp low).trans_eq (mul_comm _ _)

end AFEquality.Parabolic
