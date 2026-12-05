module
public import PDELibNextR2.Variational.BrezisNirenbergEnergy
public import PDELibNextR2.Variational.MountainPassPaths

/-! The actual critical mountain-pass geometry near a first Dirichlet eigenvalue.
All trial data come from the first weak mode. The energy barrier is measured
in the pure gradient norm. 首模态给出 λ 从左侧趋近 λ₁ 时的低能通道。 -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
open PDELib.FunctionSpaces.Sobolev
open PDELib.Variational.CriticalDirichletThreshold
namespace PDELib.Variational.BrezisNirenberg
open PDELib.Variational.MountainPassPaths
variable {Ω : Set Point}
local instance : Fact (1 ≤ ENNReal.ofReal 6) := ⟨by norm_num⟩
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 900000

/-- Physical variational action expressed in the Hilbert norm of the gradient. -/
def gradientFunctional (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (lam : ℝ)
    (x : DirichletHilbert.Energy h) : ℝ := functional h lam ((DirichletHilbert.equiv h hb).symm x)

private theorem scale (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (lam : ℝ) (w : H10 h) {s : ℝ} (hs : 0 ≤ s) :
    functional h lam (s • w) = s^2*quadratic h lam w w/2 - s^6*mass h w/6 := by
  simp only [functional,quadratic_self,← energy_norm_sq h hb,← mass_norm_six h hb,
    map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]; ring

theorem gradientFunctional_zero (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (lam : ℝ) :
    gradientFunctional h hb lam 0 = 0 := by
  let e := DirichletHilbert.equiv h hb
  change functional h lam (e.symm 0) = 0
  apply (congrArg (functional h lam) e.symm.map_zero).trans
  simpa only [zero_smul,zero_pow (by decide : (2:ℕ) ≠ 0),zero_pow (by decide : (6:ℕ) ≠ 0),zero_mul,zero_div,sub_zero] using
    scale h hb lam (0:H10 h) (s := 0) le_rfl

private theorem barrier (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hn : Ω.Nonempty)
    {lam : ℝ} (hl : 0 ≤ lam) (hle : lam < first h hb hn) (w : H10 h) (hw : w ≠ 0) :
    0 < level (gradientFunctional h hb lam) 0 ((DirichletHilbert.equiv h hb) w) := by
  let e := DirichletHilbert.equiv h hb
  let k := ‖inclusion h hb‖
  let a := 1-lam/first h hb hn
  have ha : 0 < a := sub_pos.mpr ((div_lt_one (first_pos h hb hn)).mpr hle)
  have hR : 0 < ‖e w‖ := norm_pos_iff.mpr (fun hz => hw (e.injective (hz.trans e.map_zero.symm)))
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hleft : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have near : Tendsto (fun r : ℝ => k^6*r^4) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hid.pow 4).const_mul (k^6)
  have small : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < ‖e w‖ ∧ k^6*r^4 < a :=
    hleft.and ((hid.eventually_lt_const hR).and (near.eventually_lt_const ha))
  obtain ⟨r,hr,hrw,hra⟩ := small.exists
  have hJ : Continuous (gradientFunctional h hb lam) := (continuous_functional h hb lam).comp e.symm.continuous
  apply lt_of_lt_of_le (show 0 < a*r^2/3 by positivity)
  apply barrier_le_level _ hJ 0 (e w) hr.le (by simpa using hrw.le)
  intro x hx
  rw [sub_zero] at hx
  let w' := e.symm x
  have e2 : form h w' w' = r^2 := by rw [← energy_norm_sq h hb]; simpa [w',e] using congrArg (fun y : ℝ => y^2) hx
  have hq := coercive h hb hn hl w'
  change a * form h w' w' ≤ _ at hq
  rw [e2] at hq
  have hm : mass h w' ≤ k^6*r^6 := by
    rw [← mass_norm_six h hb]; dsimp only [w']; rw [e.apply_symm_apply]
    simpa only [k,mul_pow,hx] using pow_le_pow_left₀ (norm_nonneg _) ((inclusion h hb).le_opNorm x) 6
  change _ ≤ quadratic h lam w' w'/2-mass h w'/6
  nlinarith only [hq,hm,mul_le_mul_of_nonneg_right hra.le (sq_nonneg r)]

private theorem level_upper (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (lam : ℝ)
    (w : H10 h) (hq : 0 ≤ quadratic h lam w w) :
    level (gradientFunctional h hb lam) 0 ((DirichletHilbert.equiv h hb) w) ≤ quadratic h lam w w/2 := by
  let e := DirichletHilbert.equiv h hb
  let J := gradientFunctional h hb lam
  let y := e w
  have hJ : Continuous J := (continuous_functional h hb lam).comp e.symm.continuous
  let γ : Paths 0 y := ⟨⟨fun t => (t:ℝ) • y,continuous_subtype_val.smul continuous_const⟩,by simp,by simp⟩
  obtain ⟨t,ht⟩ := exists_height J hJ γ
  have hray : J (γ.val t) = (t:ℝ)^2*quadratic h lam w w/2-(t:ℝ)^6*mass h w/6 := by
    change functional h lam (e.symm ((t:ℝ) • e w)) = _
    rw [e.symm.map_smul,e.symm_apply_apply]; exact scale h hb lam w t.2.1
  have ht2 : (t:ℝ)^2 ≤ 1 := by nlinarith only [t.2.2,mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2)]
  have hm : 0 ≤ mass h w := integral_nonneg fun _ => by positivity
  have hpeak := level_le_height J hJ γ
  rw [← ht,hray] at hpeak
  nlinarith only [hpeak,mul_le_mul_of_nonneg_right ht2 hq,mul_nonneg (by positivity : 0 ≤ (t:ℝ)^6) hm]

private theorem gap_of_negative_endpoint {A M c a b : ℝ} (hz : a = 0) (he : b = A/2-M/6)
    (hm : A < M/3) (hp : 0 < c) : max a b < c := by
  rw [hz,he]; exact max_lt hp (by linarith only [hm,hp])

/-- The first eigenfunction supplies one endpoint for which the positive
mountain-pass level is strictly below the energy carried by one critical
Sobolev defect for every λ sufficiently close to λ₁ from below. -/
theorem eventually_geometry (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hn : Ω.Nonempty) :
    ∃ w : H10 h, H10.toL2 h w ≠ 0 ∧ ∀ᶠ lam in 𝓝[<] (first h hb hn),
      0 < lam ∧ lam < first h hb hn ∧
      let J := gradientFunctional h hb lam
      let y := (DirichletHilbert.equiv h hb) w
      max (J 0) (J y) < level J 0 y ∧ ‖inclusion h hb‖^3*(3*level J 0 y)<1 := by
  let l := first h hb hn
  let e := DirichletHilbert.equiv h hb
  let k := ‖inclusion h hb‖
  obtain ⟨w,hwn,hm⟩ := (Classical.choose_spec (PDELib.Elliptic.DirichletSpectrum.first_eigenvalue h hb (by norm_num) hn)).2.2
  have heig : form h w w = l*‖H10.toL2 h w‖^2 := by
    have hh := hm w
    rw [← l2Pair_eq_integral,l2Pair,real_inner_self_eq_norm_sq] at hh
    exact hh
  have hw : w ≠ 0 := fun H => hwn (H ▸ (H10.toL2 h).map_zero)
  have mk : 0 < mass h w := by
    rw [← mass_norm_six h hb]
    apply pow_pos (norm_pos_iff.mpr ?_)
    intro hz
    apply hwn
    apply Lp.ext
    have hh := (energy_inclusion_ae h hb w).symm
    rw [hz] at hh
    exact hh.trans ((Lp.coeFn_zero ℝ (ENNReal.ofReal 6) _).trans (Lp.coeFn_zero ℝ 2 _).symm)
  let A (lam : ℝ) := (l-lam)*‖H10.toL2 h w‖^2
  have hid : Tendsto (fun r : ℝ => r) (𝓝[<] l) (𝓝 l) := nhdsWithin_le_nhds
  have hright : ∀ᶠ r : ℝ in 𝓝[<] l, r < l := self_mem_nhdsWithin
  have hA : Tendsto A (𝓝[<] l) (𝓝 0) := by
    simpa [A] using ((tendsto_const_nhds (x := l)).sub hid).mul_const (‖H10.toL2 h w‖^2)
  have hscale : Tendsto (fun lam => k^3*(3*(A lam/2))) (𝓝[<] l) (𝓝 0) := by simpa using ((hA.div_const 2).const_mul 3).const_mul (k^3)
  refine ⟨w,hwn,?_⟩
  filter_upwards [hid.eventually_const_lt (first_pos h hb hn), hright,
    hA.eventually_lt_const (show 0 < mass h w/3 by positivity),hscale.eventually_lt_const zero_lt_one] with lam hl hle hneg hsmall
  have hq : quadratic h lam w w = A lam := by rw [quadratic_self,heig]; dsimp only [A]; ring
  let J := gradientFunctional h hb lam
  let y := e w
  have hy : J y = A lam/2-mass h w/6 := by change functional h lam (e.symm (e w)) = _; rw [e.symm_apply_apply,functional,hq]
  have hz : J 0 = 0 := gradientFunctional_zero h hb lam
  have hpos := barrier h hb hn hl.le hle w hw
  refine ⟨hl,hle,gap_of_negative_endpoint hz hy hneg hpos,?_⟩
  have hA0 : 0 ≤ A lam := mul_nonneg (sub_nonneg.mpr hle.le) (sq_nonneg _)
  have hlev : level J 0 y ≤ A lam/2 := (level_upper h hb lam w (hA0.trans_eq hq.symm)).trans_eq (congrArg (fun x : ℝ => x/2) hq)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlev (by norm_num : (0:ℝ)≤3)) (by positivity : 0 ≤ k^3)).trans_lt hsmall

end PDELib.Variational.BrezisNirenberg
