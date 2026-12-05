import PDELibBubble.Physical
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace PDELibBubble.Center
open Disk Jacobi Physical

def mode (a x y : ℝ) := (radiusSq x y-a)/(radiusSq x y+a)
def lift (a L T : ℝ) (g : ℝ → ℝ) (x y : ℝ) :=
  if radiusSq x y=0 then -(green L g T/z T)*mode a x y else pull a (inverse L T g) x y

private theorem empty {L t : ℝ} (ht : t≤L) {g : ℝ → ℝ} (hg : ∀ s≤L, g s=0) :
    green L g t = 0 := by
  have Z (v : ℝ → ℝ) : prim L (v*g) t=0 := by
    unfold prim
    calc
      _ = ∫ _ in L..t, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_comm,uIcc_of_le ht] at hs
        simp [hg s hs.2]
      _ = 0 := by simp
  simp [green,Z]

theorem inner {a L T x y : ℝ} (ha : 0<a) {g : ℝ → ℝ} (hg : ∀ s≤L, g s=0)
    (hq : radiusSq x y < a*Real.exp (2*L)) :
    lift a L T g x y = -(green L g T/z T)*mode a x y := by
  by_cases h : radiusSq x y=0
  · simp [lift,h]
  have hp : 0<radiusSq x y := lt_of_le_of_ne (by unfold radiusSq;positivity) (Ne.symm h)
  have hl : logRadius a (radiusSq x y)≤L := by
    apply (div_le_iff₀ (by norm_num : 0<(2:ℝ))).2
    rw [Real.log_le_iff_le_exp (div_pos hp ha)]
    apply (div_le_iff₀ ha).2; simpa [mul_comm] using hq.le
  simp [lift,h,pull,inverse,empty hl hg,dilation ha hp,mode]

private theorem axis_deriv {a : ℝ} (ha : 0<a) (x : ℝ) :
    HasDerivAt (fun s : ℝ => (s^2-a)/(s^2+a)) (4*a*x/(x^2+a)^2) x := by
  have d := ((hasDerivAt_id x).pow 2)
  convert ((d.sub_const a).div (d.add_const a) (by positivity : x^2+a≠0)) using 1
  · rfl
  · simp [id];ring

private theorem at_center {a : ℝ} (ha : 0<a) (c : ℝ) :
    deriv (deriv (fun x : ℝ => c*((x^2-a)/(x^2+a)))) 0 = c*4/a := by
  have d (x : ℝ) := ((axis_deriv ha x).const_mul c).deriv
  rw [show deriv (fun x : ℝ => c*((x^2-a)/(x^2+a)))=(fun x => c*(4*a*x/(x^2+a)^2)) from funext d]
  have D : HasDerivAt (fun x : ℝ => c*(4*a*x/(x^2+a)^2)) _ 0 :=
    ((((hasDerivAt_id (0:ℝ)).const_mul (4*a)).div ((((hasDerivAt_id (0:ℝ)).pow 2).add_const a).pow 2)
       (by simpa using pow_ne_zero 2 ha.ne')).const_mul c)
  rw [D.deriv];simp [id];field_simp

theorem center_equation {a : ℝ} (ha : 0<a) (L T : ℝ) {g : ℝ → ℝ} (hg : ∀ s≤L, g s=0) :
    lap (lift a L T g) 0 0 + load a*Real.exp (profile a 0 0)*lift a L T g 0 0=0 := by
  let c := -(green L g T/z T)
  have pos : 0<a*Real.exp (2*L) := by positivity
  have U : ∀ᶠ x : ℝ in 𝓝 0, x^2<a*Real.exp (2*L) :=
    (isOpen_lt (continuous_id.pow 2) continuous_const).mem_nhds (by simpa using pos)
  have X : (fun x => lift a L T g x 0) =ᶠ[𝓝 0] (fun x => c*((x^2-a)/(x^2+a))) := by
    filter_upwards [U] with x hx
    simpa [mode,radiusSq,c] using inner (T:=T) (x:=x) (y:=0) ha hg (by simpa [radiusSq] using hx)
  have Y : (fun x => lift a L T g 0 x) =ᶠ[𝓝 0] (fun x => c*((x^2-a)/(x^2+a))) := by
    filter_upwards [U] with x hx
    simpa [mode,radiusSq,c] using inner (T:=T) (x:=0) (y:=x) ha hg (by simpa [radiusSq] using hx)
  unfold lap
  have X0 : lift a L T g 0 0 = c*((0^2-a)/(0^2+a)) := X.self_of_nhds
  rw [X.deriv.deriv_eq,Y.deriv.deriv_eq,at_center ha,density ha,X0]
  simp [load,radiusSq];field_simp;ring

theorem away {a L x y : ℝ} (ha : 0<a) {g : ℝ → ℝ} (hg : Continuous g)
    (hs : 0<radiusSq x y) :
    radiusSq x y * (lap (lift a L (outer a) g) x y+
       load a*Real.exp (profile a x y)*lift a L (outer a) g x y)=g (logRadius a (radiusSq x y)) := by
  let F := pull a (inverse L (outer a) g)
  have X : (fun s => lift a L (outer a) g s y) =ᶠ[𝓝 x] (fun s => F s y) := by
    have U : ∀ᶠ s in 𝓝 x, 0<radiusSq s y := (isOpen_lt continuous_const (show Continuous (fun s => radiusSq s y) by unfold radiusSq;fun_prop)).mem_nhds hs
    exact U.mono fun s h => ite_eq_right h.ne'
  have Y : (fun s => lift a L (outer a) g x s) =ᶠ[𝓝 y] (fun s => F x s) := by
    have U : ∀ᶠ s in 𝓝 y, 0<radiusSq x s := (isOpen_lt continuous_const (show Continuous (fun s => radiusSq x s) by unfold radiusSq;fun_prop)).mem_nhds hs
    exact U.mono fun s h => ite_eq_right h.ne'
  have D : lap (lift a L (outer a) g) x y = lap F x y := congrArg₂ (·+·) X.deriv.deriv_eq Y.deriv.deriv_eq
  have Xv : lift a L (outer a) g x y=F x y := X.self_of_nhds
  rw [D,Xv];exact jacobi_equation ha L hg hs

private theorem outer_lower {a : ℝ} (ha : 0<a) (hsmall : a≤1/3) :
    1/2 ≤ z (outer a) := by
  rw [outer,dilation ha (by norm_num)]
  apply (le_div_iff₀ (by positivity)).2
  linarith

theorem trace {a x y L : ℝ} (ha : 0<a) (hsmall : a≤1/3)
    (g : ℝ → ℝ) (hb : radiusSq x y=1) : lift a L (outer a) g x y=0 := by
  have hz := outer_lower ha hsmall
  simpa [lift,hb,pull,outer] using (Jacobi.boundary L (outer a) g (by linarith))

theorem full_bound {a L x y : ℝ} (ha : 0<a) (hsmall : a≤1/3) (hLT : L≤outer a)
    (hb : radiusSq x y≤1) {g : ℝ → ℝ} (hg : Continuous g) (hvan : ∀ t≤L, g t=0)
    (hm : prim L (z*g) (outer a)=0) :
    |lift a L (outer a) g x y| ≤ 6*size L (outer a) g := by
  let s := radiusSq x y
  have hs : 0≤s := by dsimp [s,radiusSq]; positivity
  by_cases hin : s<a*Real.exp (2*L)
  · rw [inner ha hvan hin]
    have hmode : |mode a x y| ≤ 1 := by
      change |(s-a)/(s+a)|≤1
      apply abs_le.mpr
      exact ⟨(le_div_iff₀ (by positivity)).2 (by linarith),
        (div_le_iff₀ (by positivity)).2 (by linarith)⟩
    have H := green_bound hLT le_rfl hg hm
    have Z := outer_lower ha hsmall
    have P : 0<z (outer a) := by linarith
    have NS : 0≤size L (outer a) g := by linarith [abs_nonneg (green L g (outer a))]
    rw [abs_mul,abs_neg]
    refine (mul_le_of_le_one_right (abs_nonneg _) hmode).trans ?_
    rw [abs_div,abs_of_pos P]
    apply (div_le_iff₀ P).2
    nlinarith [mul_nonneg NS (show 0≤z (outer a)-1/2 by linarith)]
  · have pos : 0<s := lt_of_lt_of_le (by positivity : 0<a*Real.exp (2*L)) (le_of_not_gt hin)
    have H : L≤logRadius a s := by
      suffices 2*L≤2*logRadius a s by linarith
      apply Real.exp_le_exp.mp
      rw [exp_chart ha pos]
      apply (le_div_iff₀ ha).2
      simpa [mul_comm] using le_of_not_gt hin
    simp only [lift,ite_eq_right (show radiusSq x y≠0 from pos.ne')]
    exact physical_bound ha hsmall pos H hb hg hm

end PDELibBubble.Center
