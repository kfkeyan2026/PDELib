import PDELibBubble.Disk
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace PDELibBubble.Disk

/-- At fixed peak, the unknown radial core scale varies with the load. -/
def shotScale (a l : ℝ) := a*load a/l
def shift (b l : ℝ) := Real.log (load b/l)
def shot (a l x y : ℝ) := profile (shotScale a l) x y + shift (shotScale a l) l
def correction (a l x y : ℝ) := shot a l x y-profile a x y

theorem load_pos {a : ℝ} (ha : 0<a) : 0<load a := by unfold load; positivity
theorem shot_pos {a l : ℝ} (ha : 0<a) (hl : 0<l) : 0<shotScale a l :=
  div_pos (mul_pos ha (load_pos ha)) hl

theorem lap_add_const (u : ℝ → ℝ → ℝ) (c x y : ℝ) :
    lap (fun s t => u s t+c) x y = lap u x y := by simp [lap,deriv_add_const]

theorem shot_equation {a l : ℝ} (ha : 0<a) (hl : 0<l) (x y : ℝ) :
    -lap (shot a l) x y = l * Real.exp (shot a l x y) := by
  have hb := shot_pos ha hl
  unfold shot
  rw [lap_add_const,classical_equation hb,Real.exp_add]
  unfold shift
  rw [Real.exp_log (div_pos (load_pos hb) hl)]
  field_simp

theorem center_value {a l : ℝ} (ha : 0<a) (hl : 0<l) :
    correction a l 0 0 = 0 := by
  have hb := shot_pos ha hl
  apply sub_eq_zero.mpr
  apply Real.exp_injective
  simp only [shot, Real.exp_add, density hb, density ha,shift,
    Real.exp_log (div_pos (load_pos hb) hl),radiusSq]
  have h1 : 1+shotScale a l≠0 := by positivity
  dsimp [load]
  field_simp
  unfold shotScale load
  field_simp
  ring

theorem shot_boundary {a l x y : ℝ} (h : radiusSq x y=1) :
    shot a l x y = shift (shotScale a l) l := by simp [shot,boundary h]

theorem reduced_iff {a l : ℝ} (ha : 0<a) (hl : 0<l) :
    shift (shotScale a l) l = 0 ↔ l = load a := by
  let b := shotScale a l
  have hb : 0<b := shot_pos ha hl
  constructor
  · intro hs
    have he := congrArg Real.exp hs
    change Real.exp (Real.log (load b/l))=Real.exp 0 at he
    rw [Real.exp_log (div_pos (load_pos hb) hl),Real.exp_zero] at he
    have eql := (div_eq_one_iff_eq hl.ne').mp he
    have C := center_value ha hl
    change profile b 0 0 + shift b l - profile a 0 0 = 0 at C
    change shift b l = 0 at hs
    rw [hs,add_zero] at C
    have V := congrArg Real.exp (sub_eq_zero.mp C)
    rw [density hb,density ha] at V
    simp only [radiusSq,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] at V
    field_simp at V
    have E : (1+b)*a = (1+a)*b := by
      nlinarith [sq_nonneg ((1+b)*a-(1+a)*b),
        mul_self_inj_of_nonneg (show 0≤(1+b)*a by positivity) (show 0≤(1+a)*b by positivity) |>.mp
          (show ((1+b)*a)*((1+b)*a)=((1+a)*b)*((1+a)*b) by nlinarith only [V])]
    have e : b=a := by linarith
    simpa [e] using eql.symm
  · rintro rfl
    have hp := load_pos ha
    simp [shift,shotScale,hp.ne']

theorem nonlinear_correction {a l : ℝ} (ha : 0<a) (hl : 0<l) (x y : ℝ) :
    -lap (fun s t => profile a s t + correction a l s t) x y =
       l*Real.exp (profile a x y)*Real.exp (correction a l x y) := by
  rw [mul_assoc,←Real.exp_add]
  simpa [correction,add_sub_cancel_left,add_comm] using shot_equation ha hl x y

theorem correction_nonzero {a l : ℝ} (ha : 0<a) (hl : 0<l) (detuned : l≠load a) :
    correction a l 1 0 ≠ 0 := by
  have hs : radiusSq 1 0=1 := by norm_num [radiusSq]
  simpa [correction,shot_boundary hs,boundary hs] using fun h => detuned ((reduced_iff ha hl).mp h)

theorem matched {a : ℝ} (ha : 0<a) (x y : ℝ) :
    correction a (load a) x y=0 := by simp [correction,shot,shift,shotScale,(load_pos ha).ne']

theorem concentration_peak : Tendsto (fun a => profile a 0 0) (𝓝[>] 0) atTop := by
  have A : Tendsto (fun a : ℝ => 2*Real.log (1+a)) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun a : ℝ => 2*Real.log (1+a)) 0 := by fun_prop (disch := norm_num)
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have B := Real.tendsto_log_nhdsGT_zero
  have D : Tendsto (fun a : ℝ => 2*Real.log a) (𝓝[>] 0) atBot := B.const_mul_atBot (by norm_num)
  simpa [profile,radiusSq,sub_eq_add_neg] using A.add_atTop (tendsto_neg_atBot_atTop.comp D)

theorem outer_limit {x y : ℝ} (hr : 0<radiusSq x y) :
    Tendsto (fun a => profile a x y) (𝓝[>] 0) (𝓝 (-2*Real.log (radiusSq x y))) := by
  have h : ContinuousAt (fun a => profile a x y) 0 := by unfold profile; fun_prop (disch := simp [hr.ne'])
  simpa [profile] using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem projection_remainder {a : ℝ} (ha : 0<a) (x y : ℝ) :
    |profile a x y - (whole a x y-Real.log (8*a))| ≤ 2*a := by
  have h := Real.log_le_sub_one_of_pos (show 0<1+a by positivity)
  have hp := Real.log_nonneg (show 1≤1+a by linarith)
  rw [show profile a x y - (whole a x y-Real.log (8*a))=2*Real.log (1+a) by unfold profile whole;ring,
    abs_of_nonneg (by positivity)]
  linarith

/-- Polar area integral for the equation density over the disk of radius R. -/
theorem mass {a : ℝ} (ha : 0<a) (R : ℝ) :
    (∫ r in 0..R, 2*Real.pi*r*(load a*Real.exp (profile a r 0))) =
      8*Real.pi*R^2/(a+R^2) := by
  let M (r : ℝ) := 8*Real.pi*r^2/(a+r^2)
  have d (r : ℝ) : HasDerivAt M (2*Real.pi*r*(load a*Real.exp (profile a r 0))) r := by
    have h := (hasDerivAt_id r).pow 2
    have hn : a+r^2≠0 := by positivity
    have hd : HasDerivAt M _ r := (h.const_mul (8*Real.pi)).div ((hasDerivAt_const r a).add h) hn
    convert hd using 1
    rw [density ha]
    simp [load,radiusSq,id]
    field_simp;ring
  have cont : Continuous (fun r : ℝ => 2*Real.pi*r*(load a*Real.exp (profile a r 0))) := by
    simp_rw [density ha]
    unfold radiusSq
    fun_prop (disch := first | positivity | exact fun r => by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => d r) (cont.intervalIntegrable _ _)]
  simp [M]

end PDELibBubble.Disk
