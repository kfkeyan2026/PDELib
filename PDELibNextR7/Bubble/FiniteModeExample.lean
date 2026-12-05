import PDELibNextR7.Bubble.FiniteModeInverse

/-! Nonzero simultaneous dipole/quadrupole instance of the assembled physical
inverse. Original PDELib implementation, private research only, 2026. -/
noncomputable section
open Real Set Filter Topology
open scoped ContDiff
namespace PDELibNextR7.FiniteModeExample
open PDELibBubble.Disk PDELibBubble.Physical
open PDELibNextR6 PDELibNextR7.FiniteModeInverse

def data (t : ℝ) := max 0 t
def a := Real.exp (-4)
def r := Real.exp (-1)
def solution := inverse a (-1) data data data

theorem data_continuous : Continuous data := continuous_const.max continuous_id

theorem data_inner (t : ℝ) (ht : t≤-1) : data t=0 := max_eq_left (by linarith)

theorem radius_identity : radiusSq r 0=Real.exp (-2) := by
  unfold radiusSq r
  rw [zero_pow (by norm_num : 2≠0),add_zero,pow_two,←Real.exp_add]
  norm_num

theorem chart_identity : logRadius a (radiusSq r 0)=1 := by
  rw [radius_identity]
  unfold logRadius a
  rw [←Real.exp_sub,Real.log_exp]
  norm_num

theorem outer_identity : outer a=2 := by
  unfold outer logRadius a
  rw [one_div,←Real.exp_neg,Real.log_exp]
  norm_num

theorem point_inside : radiusSq r 0<1 := by
  rw [radius_identity]
  exact Real.exp_lt_one_iff.mpr (by norm_num)

theorem source_at_chart : TranslationCutoff.source (logRadius a (radiusSq r 0))=0 := by
  rw [chart_identity]
  exact TranslationCutoff.source_zero (by norm_num)

/-- Both angular components of the prescribed source are genuinely nonzero
at an interior point; the translation projection does not erase this datum. -/
theorem two_modes_positive :
    0 < Dipole.forcing a (TranslationCutoff.project (-1) (outer a) data) r 0 ∧
    0 < QuadrupoleCenter.forcing a data r 0 := by
  have hr : 0<radiusSq r 0 := by rw [radius_identity];positivity
  have ha : 0<a := Real.exp_pos _
  have he : TranslationCutoff.project (-1) (outer a) data (logRadius a (radiusSq r 0))=1 := by
    rw [TranslationCutoff.project,source_at_chart,chart_identity]
    norm_num [data]
  constructor
  · simp only [Dipole.forcing,ite_eq_right hr.ne',he]
    exact mul_pos (div_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))
      (mul_pos (Real.sqrt_pos.mpr ha) hr)) (by norm_num)
  · simp only [QuadrupoleCenter.forcing,ite_eq_right hr.ne',chart_identity,data]
    norm_num only [max_eq_right (by norm_num : (0:ℝ)≤1),zero_pow (by norm_num : 2≠0),sub_zero,mul_one]
    exact div_pos (sq_pos_of_pos (Real.exp_pos _)) (sq_pos_of_pos hr)

theorem source_positive : 0<projectedSource a (-1) data data data r 0 := by
  have hr : 0<radiusSq r 0 := by rw [radius_identity];positivity
  have hswap : radiusSq 0 r=radiusSq r 0 := by simp [radiusSq,add_comm]
  have he := Dipole.forcing_project a (-1) r 0 data
  have hy : Dipole.forcing a data 0 r=0 := by simp [Dipole.forcing,hswap,hr.ne']
  have hcutx : Dipole.forcing a TranslationCutoff.source r 0=0 := by
    simp [Dipole.forcing,hr.ne',source_at_chart]
  have hcuty : Dipole.forcing a TranslationCutoff.source 0 r=0 := by
    simp [Dipole.forcing,hswap,hr.ne']
  have X := two_modes_positive.1
  have Q := two_modes_positive.2
  unfold projectedSource source
  rw [hy,hcutx,hcuty]
  rw [hcutx] at he
  linarith

theorem classical_solution :
    ContDiff ℝ 2 (fun z : ℝ × ℝ => solution z.1 z.2) ∧
    (∀ x y, lap solution x y+Bubble.potential a x y*solution x y=
      projectedSource a (-1) data data data x y) ∧
    (∀ x y, radiusSq x y=1 → solution x y=0) :=
  FiniteModeInverse.classical_solution (Real.exp_pos _) le_rfl data_continuous data_continuous
    data_continuous data_inner data_inner data_inner

/-- The constructed classical solution is nonzero somewhere in the open disk. -/
theorem nonzero_in_disk : ∃ x y : ℝ, radiusSq x y<1 ∧ solution x y≠0 := by
  by_contra hn
  push Not at hn
  have hz : solution r 0=0 := hn r 0 point_inside
  have Ux : (fun x => solution x 0)=ᶠ[𝓝 r] (fun _ => (0:ℝ)) := by
    have U : ∀ᶠ x : ℝ in 𝓝 r, radiusSq x 0<1 := (isOpen_lt (show Continuous (fun x => radiusSq x 0) by unfold radiusSq;fun_prop)
      continuous_const).mem_nhds point_inside
    exact U.mono fun x hx => hn x 0 hx
  have Uy : (fun y => solution r y)=ᶠ[𝓝 0] (fun _ => (0:ℝ)) := by
    have U : ∀ᶠ y : ℝ in 𝓝 0, radiusSq r y<1 := (isOpen_lt (show Continuous (fun y => radiusSq r y) by unfold radiusSq;fun_prop)
      continuous_const).mem_nhds point_inside
    exact U.mono fun y hy => hn r y hy
  have hlap : lap solution r 0=0 := by
    unfold lap
    rw [Ux.deriv.deriv_eq,Uy.deriv.deriv_eq]
    simp
  have H := classical_solution.2.1 r 0
  rw [hlap,hz,mul_zero,add_zero] at H
  linarith [source_positive]

end PDELibNextR7.FiniteModeExample
