module

public import PDELib.FunctionSpaces.Sobolev.SubcriticalCompactness

/-! # All finite exponents on planar bounded open sets
任意有界平面开集的零迹 H¹ 函数属于每个有限的 Lʳ。证明将弱梯度的指数
降至 p<2，再取临界共轭指数 2p/(2−p)。 -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PDELib.FunctionSpaces.Sobolev
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- On a set of finite volume, the defining smooth approximants and the chosen
weak gradient also converge at every smaller Sobolev exponent at least one. -/
theorem MemW01p.lowerExponent {Ω : Set E} [IsFiniteMeasure (volume.restrict Ω)]
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q ≠ ⊤)
    {f : E → ℝ} (hf : MemW01p q f Ω) : MemW01p p f Ω := by
  obtain ⟨w,φ,hs,hc,ht,hf0,hg⟩ := hf.2
  let v : W1pWitness p f Ω := {
    one_le := hp
    memLp := w.memLp.mono_exponent hpq
    weakGrad := w.weakGrad
    weakGrad_component_memLp := fun i => (w.weakGrad_component_memLp i).mono_exponent hpq
    isWeakGrad := w.isWeakGrad }
  have pp := zero_lt_one.trans_le hp
  have preal : 0 < p.toReal := ENNReal.toReal_pos pp.ne' (hpq.trans_lt hq.lt_top).ne
  have nonneg : 0 ≤ 1/p.toReal-1/q.toReal := sub_nonneg.mpr
    (one_div_le_one_div_of_le preal (ENNReal.toReal_mono hq hpq))
  let μ := volume.restrict Ω
  have lower (g : ℕ → E → ℝ) (h : Tendsto (fun n => eLpNorm (g n) q μ) atTop (𝓝 0)) :
      Tendsto (fun n => eLpNorm (g n) p μ) atTop (𝓝 0) := by
    have lim := ENNReal.Tendsto.mul_const h (Or.inr
      (ENNReal.rpow_ne_top_of_nonneg nonneg (measure_ne_top μ Set.univ)))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun _ : ℕ => (0 : ℝ≥0∞)) tendsto_const_nhds (by simpa only [zero_mul] using lim)
    · intro n
      exact zero_le
    · intro n
      exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hpq pp
  exact ⟨v.memW1p,v,φ,hs,hc,ht,lower _ hf0, fun i => lower _ (hg i)⟩

/-- Every planar zero-boundary H¹ class has its given representative in every
finite Lʳ space (r≥1), without any boundary regularity hypothesis. -/
theorem H10.memLp_planar {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {r : ℝ} (hr : 1 ≤ r) (u : H10 hΩ) :
    MemLp (H10.toL2 hΩ u) (ENNReal.ofReal r) (volume.restrict Ω) := by
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  by_cases hr2 : r ≤ 2
  · exact (Lp.memLp _).mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hr2)
  let p := 2*r/(r+2)
  have hden : 0 < r+2 := by linarith
  have hp : 1 ≤ p := by dsimp [p]; rw [le_div_iff₀ hden]; linarith
  have hp2 : p < 2 := by dsimp [p]; rw [div_lt_iff₀ hden]; linarith
  have hexp : (2:ℝ)*p/(2-p)=r := by
    rw [div_eq_iff (sub_ne_zero.mpr hp2.ne')]
    dsimp [p]
    field_simp
    ring
  have hw := (u.memH01 hΩ).lowerExponent
    (p := ENNReal.ofReal p) (by simpa using ENNReal.ofReal_le_ofReal hp)
    (by simpa using ENNReal.ofReal_le_ofReal hp2.le) (by norm_num)
  have he := hw.memLp_critical hΩ hp (by norm_num; exact hp2)
  simpa only [Nat.cast_ofNat,hexp] using he

/-- Continuous inclusion implemented on the original L² equivalence class. -/
def H10.planarInclusion {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {r : ℝ} (hr : 1 ≤ r) [Fact (1 ≤ ENNReal.ofReal r)] :
    H10 hΩ →L[ℝ] DomainLp (ENNReal.ofReal r) Ω :=
  changeExponent (V := H10 hΩ) (μ := volume.restrict Ω) (p := 2) (q := ENNReal.ofReal r)
    (H10.toL2 hΩ) (H10.memLp_planar hΩ hb hr)
end PDELib.FunctionSpaces.Sobolev
