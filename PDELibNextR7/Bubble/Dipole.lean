import PDELibNextR7.Bubble.DipoleGeometry
import PDELibNextR7.Bubble.TranslationGreen

/-! Physical resonant-channel right inverse, including the bubble centre.
Original private PDELib proofs. The source vanishes in a neighbourhood of the
centre. The estimate is in TranslationGreen.size, not a claimed general-domain
PDE norm. The two angular directions are related by Cartesian interchange. -/
noncomputable section
open Real Filter Topology Set
namespace PDELibNextR7.Dipole
open PDELibBubble.Disk PDELibBubble.Physical PDELibBubble.Jacobi

def solution (a L : ℝ) (g : ℝ → ℝ) (x y : ℝ) :=
  field a (TranslationGreen.inverse L (outer a) g) x y/Real.sqrt a

def lift (a L : ℝ) (g : ℝ → ℝ) (x y : ℝ) :=
  if radiusSq x y=0 then 0 else solution a L g x y

def forcing (a : ℝ) (g : ℝ → ℝ) (x y : ℝ) :=
  if radiusSq x y=0 then 0 else
    x*Real.exp (-logRadius a (radiusSq x y))/(Real.sqrt a*radiusSq x y)*
      g (logRadius a (radiusSq x y))

private theorem lap_div (f : ℝ → ℝ → ℝ) (c x y : ℝ) :
    lap (fun x y => f x y/c) x y=lap f x y/c := by
  simp only [lap,deriv_div_const]
  ring

theorem equation {a : ℝ} (ha : 0<a) (L : ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    {x y : ℝ} (hs : 0<radiusSq x y) :
    lap (solution a L g) x y+PDELibNextR6.Bubble.potential a x y*solution a L g x y=
      forcing a g x y := by
  let T := outer a
  let v := TranslationGreen.inverse L T g
  let v' := fun t => TranslationGreen.slope L g t-(TranslationGreen.green L g T/TranslationGreen.w T)*TranslationGreen.dw t
  let v'' := fun t => (1-2*p t)*v t+g t
  have D (t : ℝ) : HasDerivAt v (v' t) t := TranslationGreen.inverse_deriv L T t hg
  have DD (t : ℝ) : HasDerivAt v' (v'' t) t := TranslationGreen.inverse_second_deriv L T t hg
  change lap (fun x y => field a v x y/Real.sqrt a) x y+
    PDELibNextR6.Bubble.potential a x y*(field a v x y/Real.sqrt a)=_
  rw [lap_div,cartesian_lap ha D DD hs]
  have hn : radiusSq x y≠0 := hs.ne'
  have hA : a+radiusSq x y≠0 := by positivity
  have hsq : Real.sqrt a≠0 := (Real.sqrt_pos.mpr ha).ne'
  have pot : radiusSq x y*(8*a/(a+radiusSq x y)^2)=2*p (logRadius a (radiusSq x y)) := by
    unfold p
    rw [PDELibBubble.Physical.dilation ha hs,add_comm (radiusSq x y) a]
    field_simp;ring
  simp only [forcing,ite_eq_right hn]
  unfold field radial PDELibNextR6.Bubble.potential
  dsimp [v'']
  field_simp at pot ⊢
  linear_combination x*v (logRadius a (radiusSq x y))*pot

theorem outer_zero {a L x y : ℝ} {g : ℝ → ℝ} (hb : radiusSq x y=1) :
    lift a L g x y=0 := by
  simp [lift,hb,solution,field,radial,show logRadius a 1=outer a from rfl,TranslationGreen.trace]

theorem inner {a L x y : ℝ} (ha : 0<a) {g : ℝ → ℝ}
    (hg : ∀ t≤L, g t=0) (hinner : radiusSq x y<a*Real.exp (2*L)) :
    lift a L g x y= -(TranslationGreen.green L g (outer a)/TranslationGreen.w (outer a))*(2*a/Real.sqrt a)*
      PDELibNextR6.Bubble.translationX a x y := by
  by_cases hzero : radiusSq x y=0
  · have hx : x=0 := by unfold radiusSq at hzero;nlinarith [sq_nonneg y,sq_nonneg x]
    simp only [lift,ite_eq_left hzero]
    simp [hx,PDELibNextR6.Bubble.translationX]
  have hs : 0<radiusSq x y := lt_of_le_of_ne (by unfold radiusSq;positivity) (Ne.symm hzero)
  have hlog : logRadius a (radiusSq x y)≤L := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
    rw [Real.log_le_iff_le_exp (div_pos hs ha)]
    apply (div_le_iff₀ ha).2
    simpa [mul_comm] using hinner.le
  have E : Real.exp (-logRadius a (radiusSq x y))*Real.exp (logRadius a (radiusSq x y))=1 := by
    rw [←Real.exp_add];simp
  have F : Real.exp (-logRadius a (radiusSq x y))*TranslationGreen.w (logRadius a (radiusSq x y))=
      2*a/(a+radiusSq x y) := by
    unfold TranslationGreen.w
    rw [←mul_assoc,E,one_mul,PDELibBubble.Physical.dilation ha hs]
    have hA : a+radiusSq x y≠0 := by positivity
    have hS : radiusSq x y+a≠0 := by positivity
    field_simp;ring
  simp only [lift,ite_eq_right hzero,solution,field,radial,TranslationGreen.inverse_inner (outer a) hlog hg]
  calc
    _ = -(TranslationGreen.green L g (outer a)/TranslationGreen.w (outer a))*
      (x*(Real.exp (-logRadius a (radiusSq x y))*TranslationGreen.w (logRadius a (radiusSq x y))))/Real.sqrt a := by ring
    _ = _ := by rw [F];unfold PDELibNextR6.Bubble.translationX;ring

theorem center_equation {a L : ℝ} (ha : 0<a) {g : ℝ → ℝ}
    (hg : ∀ t≤L, g t=0) :
    lap (lift a L g) 0 0+PDELibNextR6.Bubble.potential a 0 0*lift a L g 0 0=0 := by
  let c := -(TranslationGreen.green L g (outer a)/TranslationGreen.w (outer a))*(2*a/Real.sqrt a)
  have pos : 0<a*Real.exp (2*L) := by positivity
  have U : ∀ᶠ x : ℝ in 𝓝 0, x^2<a*Real.exp (2*L) :=
    (isOpen_lt (continuous_id.pow 2) continuous_const).mem_nhds (by simpa using pos)
  have X : (fun x => lift a L g x 0)=ᶠ[𝓝 0]
      (fun x => c*PDELibNextR6.Bubble.translationX a x 0) := by
    filter_upwards [U] with x hx
    exact inner ha hg (by simpa [radiusSq] using hx)
  have Y : (fun y => lift a L g 0 y)=ᶠ[𝓝 0]
      (fun y => c*PDELibNextR6.Bubble.translationX a 0 y) := by
    filter_upwards [U] with y hy
    exact inner ha hg (by simpa [radiusSq] using hy)
  have E := PDELibNextR6.Bubble.translationX_equation ha 0 0
  have X0 : lift a L g 0 0=c*PDELibNextR6.Bubble.translationX a 0 0 := X.self_of_nhds
  unfold lap
  rw [X.deriv.deriv_eq,Y.deriv.deriv_eq,X0]
  simp only [deriv_const_mul_field',deriv_const_mul_field]
  unfold lap at E
  linear_combination c*E

theorem full_equation {a L : ℝ} (ha : 0<a) {g : ℝ → ℝ}
    (hg : Continuous g) (hvan : ∀ t≤L, g t=0) (x y : ℝ) :
    lap (lift a L g) x y+PDELibNextR6.Bubble.potential a x y*lift a L g x y=
      forcing a g x y := by
  by_cases hz : radiusSq x y=0
  · have hx : x=0 := by unfold radiusSq at hz;nlinarith [sq_nonneg y,sq_nonneg x]
    have hy : y=0 := by unfold radiusSq at hz;nlinarith [sq_nonneg y,sq_nonneg x]
    subst x;subst y
    simpa [forcing,radiusSq] using center_equation ha hvan
  have hs : 0<radiusSq x y := lt_of_le_of_ne (by unfold radiusSq;positivity) (Ne.symm hz)
  have X : (fun s => lift a L g s y)=ᶠ[𝓝 x] (fun s => solution a L g s y) := by
    have U : ∀ᶠ s in 𝓝 x, 0<radiusSq s y :=
      (isOpen_lt continuous_const (show Continuous (fun s => radiusSq s y) by unfold radiusSq;fun_prop)).mem_nhds hs
    exact U.mono fun s h => ite_eq_right h.ne'
  have Y : (fun s => lift a L g x s)=ᶠ[𝓝 y] (fun s => solution a L g x s) := by
    have U : ∀ᶠ s in 𝓝 y, 0<radiusSq x s :=
      (isOpen_lt continuous_const (show Continuous (fun s => radiusSq x s) by unfold radiusSq;fun_prop)).mem_nhds hs
    exact U.mono fun s h => ite_eq_right h.ne'
  have D : lap (lift a L g) x y=lap (solution a L g) x y :=
    congrArg₂ (·+·) X.deriv.deriv_eq Y.deriv.deriv_eq
  have Xv : lift a L g x y=solution a L g x y := X.self_of_nhds
  rw [D,Xv]
  exact equation ha L hg hs

theorem full_bound {a L x y : ℝ} (ha : 0<a) (hLT : L≤outer a)
    (hb : radiusSq x y≤1) {g : ℝ → ℝ} (hg : Continuous g)
    (hvan : ∀ t≤L, g t=0) (hm : prim L (TranslationGreen.w*g) (outer a)=0) :
    |lift a L g x y|≤3*TranslationGreen.size L (outer a) g := by
  have C := TranslationGreen.trace_coefficient_bound hLT hg hm
  have S : 0≤TranslationGreen.size L (outer a) g := (abs_nonneg _).trans C
  by_cases hz : radiusSq x y=0
  · simp only [lift,ite_eq_left hz,abs_zero]
    positivity
  have hs : 0<radiusSq x y := lt_of_le_of_ne (by unfold radiusSq;positivity) (Ne.symm hz)
  have ht : logRadius a (radiusSq x y)≤outer a := by
    change Real.log (radiusSq x y/a)/2≤Real.log (1/a)/2
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos hs ha) (div_le_div_of_nonneg_right hb ha.le)) (by norm_num)
  have V : |TranslationGreen.inverse L (outer a) g (logRadius a (radiusSq x y))|≤
      3*TranslationGreen.size L (outer a) g := by
    by_cases hl : L≤logRadius a (radiusSq x y)
    · exact TranslationGreen.uniform_bound hl ht hg hm
    · rw [TranslationGreen.inverse_inner (outer a) (le_of_not_ge hl) hvan,abs_mul,abs_neg]
      have H := mul_le_of_le_one_right
        (abs_nonneg (TranslationGreen.green L g (outer a)/TranslationGreen.w (outer a)))
        (TranslationGreen.abs_w (logRadius a (radiusSq x y)))
      linarith
  have A : |x*Real.exp (-logRadius a (radiusSq x y))/Real.sqrt a|≤1 := by
    rw [abs_div,abs_of_pos (Real.sqrt_pos.mpr ha)]
    exact (div_le_one (Real.sqrt_pos.mpr ha)).mpr (angular_factor_bound ha hs)
  have F : lift a L g x y=(x*Real.exp (-logRadius a (radiusSq x y))/Real.sqrt a)*
      TranslationGreen.inverse L (outer a) g (logRadius a (radiusSq x y)) := by
    simp only [lift,ite_eq_right hz,solution,field,radial];ring
  rw [F,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) A).trans V

def liftY (a L : ℝ) (g : ℝ → ℝ) (x y : ℝ) := lift a L g y x

theorem full_equation_y {a L : ℝ} (ha : 0<a) {g : ℝ → ℝ}
    (hg : Continuous g) (hvan : ∀ t≤L, g t=0) (x y : ℝ) :
    lap (liftY a L g) x y+PDELibNextR6.Bubble.potential a x y*liftY a L g x y=
      forcing a g y x := by
  have E := full_equation ha hg hvan y x
  have P : PDELibNextR6.Bubble.potential a x y=PDELibNextR6.Bubble.potential a y x := by
    simp [PDELibNextR6.Bubble.potential,radiusSq,add_comm]
  simpa only [liftY,lap,P,add_comm] using E

end PDELibNextR7.Dipole
