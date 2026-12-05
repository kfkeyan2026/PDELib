module
public import PDELibNextR2.Variational.BrezisNirenbergEnergy
public import PDELibNextR2.Variational.CriticalDirichletSubsequence
public import PDELibNextR2.Variational.CriticalWeakPower

/-! Critical Brezis–Nirenberg compactness for 0≤λ<λ₁ on any bounded open
three-dimensional domain. The L² potential disappears from the residual by
Rellich, while the nonlinear mass is split by Brezis–Lieb. 正能级产生非零弱极限。 -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open PDELib.FunctionSpaces.Sobolev
open PDELib.Variational.CriticalDirichletThreshold
namespace PDELib.Variational.BrezisNirenberg
variable {Ω : Set Point}
local instance : Fact (1 ≤ ENNReal.ofReal 6) := ⟨by norm_num⟩
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1100000

private theorem vanish_defect {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t)
    (hs : k^3*t < 1) (hb : t ≤ k^6*t^3) : t = 0 := by
  by_contra hn
  have htpos := lt_of_le_of_ne ht (Ne.symm hn)
  have x0 : 0 ≤ k^3*t := by positivity
  have hx : (k^3*t)^2 < 1 := by nlinarith only [hs,mul_nonneg x0 (sub_nonneg.mpr hs.le)]
  have hh := mul_lt_mul_of_pos_right hx htpos
  nlinarith only [hh,hb]

private theorem defect_implies_strong (h : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {U : ℕ → H10 h} {v : H10 h} {t : ℝ}
    (hE : Tendsto (fun n => form h (U n-v) (U n-v)) atTop (𝓝 t))
    (hM : Tendsto (fun n => mass h (U n-v)) atTop (𝓝 t))
    (hs : ‖inclusion h hb‖^3*t < 1) : Tendsto U atTop (𝓝 v) := by
  let e := DirichletHilbert.equiv h hb
  let j := inclusion h hb
  have hm (w : H10 h) : mass h w ≤ ‖j‖^6*(form h w w)^3 := by
    rw [← mass_norm_six h hb w,← energy_norm_sq h hb w]
    have bd := pow_le_pow_left₀ (norm_nonneg _) (j.le_opNorm (e w)) 6
    simpa only [j,e,mul_pow,← pow_mul] using bd
  have hbd := le_of_tendsto_of_tendsto' hM ((hE.pow 3).const_mul (‖j‖^6)) (fun n => hm (U n-v))
  have ht := ge_of_tendsto' hE (fun n => (sq_nonneg _).trans_eq (energy_norm_sq h hb (U n-v)))
  have zero := vanish_defect (norm_nonneg j) ht hs hbd
  rw [zero] at hE
  have eg : Tendsto (fun n => ‖e (U n-v)‖) atTop (𝓝 0) := by
    have hh := hE.sqrt
    simpa only [← energy_norm_sq h hb,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,e] using hh
  have es (a b : H10 h) : e (a-b) = e a-e b := by
    apply eq_sub_iff_add_eq.mpr
    rw [← e.map_add]
    exact congrArg e (sub_add_cancel a b)
  have he : Tendsto (fun n => e (U n)) atTop (𝓝 (e v)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [es] using eg)
  simpa only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using ((e.symm.continuous.tendsto (e v)).comp he)

/-- Below the Sobolev concentration level every critical PS sequence has a
strongly convergent H¹₀ subsequence. A positive level yields a nonzero weak
solution of −Δv=λv+|v|⁴v with that exact variational energy. -/
theorem palais_smale (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hn : Ω.Nonempty)
    {lam : ℝ} (hl : 0 ≤ lam) (hfirst : lam < first h hb hn) {u : ℕ → H10 h} {c : ℝ}
    (hc : Tendsto (fun n => functional h lam (u n)) atTop (𝓝 c))
    {δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0)) (hnn : ∀ n, 0 ≤ δ n)
    (hr : ∀ n (z : H10 h), |quadratic h lam (u n) z - nonlinear h (u n) z| ≤ δ n*Real.sqrt (form h z z))
    (hsmall : ‖inclusion h hb‖^3*(3*c) < 1) :
    ∃ v : H10 h, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) ∧
      functional h lam v = c ∧ (0 < c → H10.toL2 h v ≠ 0) ∧
      ∀ z : H10 h, form h v z =
        lam * (∫ x in Ω, H10.toL2 h v x * H10.toL2 h z x) + nonlinear h v z := by
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨B,hB⟩ := bounded_of_residual h hb hn hl hfirst hc hd hr
  obtain ⟨v,φ,hφ,hw,h2,ha⟩ := exists_limit h hb u B hB
  let U := u ∘ φ
  have hz (z : H10 h) : quadratic h lam v z = nonlinear h v z := by
    have htest : MemLp (H10.toL2 h z) (ENNReal.ofReal 6) (volume.restrict Ω) := by
      simpa using H10.memLp_six h z
    have hnl := PDELib.Variational.CriticalWeakPower.quintic_pair (‖inclusion h hb‖₊*B)
      (fun n => value_bound h hb (U n) B (hB (φ n))) htest ha
    have hquad : Tendsto (fun n => quadratic h lam (U n) z) atTop (𝓝 (quadratic h lam v z)) :=
      (hw z).sub ((h2.inner tendsto_const_nhds).const_mul lam)
    have hdiff : Tendsto (fun n => quadratic h lam (U n) z - nonlinear h (U n) z) atTop (𝓝 0) := by
      apply squeeze_zero_norm (fun n => hr (φ n) z)
      simpa using (hd.comp hφ.tendsto_atTop).mul_const (Real.sqrt (form h z z))
    exact sub_eq_zero.mp (tendsto_nhds_unique (hquad.sub hnl) hdiff)
  have hv := (hz v).trans (nonlinear_self h v)
  have bal : Tendsto (fun n => quadratic h lam (U n) (U n)-mass h (U n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) (by simpa using (hd.comp hφ.tendsto_atTop).mul_const (B:ℝ))
    rw [Real.norm_eq_abs,← nonlinear_self]
    exact (hr (φ n) (U n)).trans (mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt (hB (φ n))).trans_eq (Real.sqrt_sq B.coe_nonneg)) (hnn _))
  have pert : Tendsto (fun n => quadratic h lam (U n) (U n)) atTop (𝓝 (3*c)) := by
    have hh := ((hc.comp hφ.tendsto_atTop).const_mul 3).sub (bal.div_const 2)
    simp only [zero_div,sub_zero] at hh
    exact hh.congr fun n => by dsimp [U,functional]; ring
  have masslim : Tendsto (fun n => mass h (U n)) atTop (𝓝 (3*c)) := by
    have hh := pert.sub bal
    simp only [sub_zero] at hh
    exact hh.congr fun n => by dsimp only [U,Function.comp_apply]; ring
  have full : Tendsto (fun n => form h (U n) (U n)) atTop (𝓝 (3*c+lam*‖H10.toL2 h v‖^2)) := by
    apply (pert.add ((h2.norm.pow 2).const_mul lam)).congr
    intro n
    rw [quadratic_self]
    dsimp only [U,Function.comp_apply]
    ring
  obtain ⟨splitE,splitM⟩ := splitting h hb B (fun n => hB (φ n)) ha hw
  let t := 3*c-mass h v
  have dmass : Tendsto (fun n => mass h (U n-v)) atTop (𝓝 t) := by
    have hh := (masslim.sub splitM).sub_const (mass h v)
    simp only [sub_zero] at hh
    exact hh.congr fun n => by dsimp only [U,Function.comp_apply]; ring
  have denergy : Tendsto (fun n => form h (U n-v) (U n-v)) atTop (𝓝 t) := by
    have hh := (full.sub splitE).sub_const (form h v v)
    simp only [sub_zero] at hh
    have he : 3*c+lam*‖H10.toL2 h v‖^2-form h v v = t := by
      rw [quadratic_self] at hv
      dsimp [t]; linarith
    rw [he] at hh
    exact hh.congr fun n => by dsimp only [U,Function.comp_apply]; ring
  have hm0 : 0 ≤ mass h v := integral_nonneg fun _ => by positivity
  have hs := defect_implies_strong h hb denergy dmass
    (hsmall.trans_le' (mul_le_mul_of_nonneg_left (show t ≤ 3*c by dsimp [t]; linarith) (by positivity)))
  have level := tendsto_nhds_unique (((continuous_functional h hb lam).tendsto v).comp hs) (hc.comp hφ.tendsto_atTop)
  refine ⟨v,φ,hφ,hs,level,?_,fun z => ?_⟩
  · intro hpos hzero
    have he : v = 0 := by
      apply Subtype.ext
      exact H1.toL2_injective h (show H10.toL2 h v = H10.toL2 h 0 by simpa using hzero)
    rw [he] at level
    have f0 : functional h lam 0 = 0 := by
      rw [functional,quadratic_self,← energy_norm_sq h hb,← mass_norm_six h hb]
      simp
    linarith
  · have hh := hz z
    rw [quadratic,l2Pair_eq_integral] at hh
    linarith

end PDELib.Variational.BrezisNirenberg
