module
public import PDELibNextR2.Variational.CriticalDirichletBounds
public import PDELib.Elliptic.DirichletSpectrum

/-! The three-dimensional Brezis–Nirenberg functional on a bounded open
domain, with its zero-order term controlled by the actual first Dirichlet
eigenvalue. 泛函与强制性常数均使用实际的 Dirichlet 形式。 -/
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
open PDELib.FunctionSpaces.Sobolev
open PDELib.Variational.CriticalDirichletThreshold
namespace PDELib.Variational.BrezisNirenberg
variable {Ω : Set Point}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-- Canonical selection of the sharp Dirichlet Rayleigh minimum, together
with a nonzero weak eigenmode by the frozen spectral theorem. -/
def first (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hn : Ω.Nonempty) : ℝ :=
  Classical.choose (PDELib.Elliptic.DirichletSpectrum.first_eigenvalue h hb (by norm_num) hn)

theorem first_pos (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hn : Ω.Nonempty) :
    0 < first h hb hn := (Classical.choose_spec
      (PDELib.Elliptic.DirichletSpectrum.first_eigenvalue h hb (by norm_num) hn)).1

theorem rayleigh (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hn : Ω.Nonempty) (u : H10 h) :
    first h hb hn * ‖H10.toL2 h u‖^2 ≤ form h u u :=
  ((Classical.choose_spec (PDELib.Elliptic.DirichletSpectrum.first_eigenvalue h hb
    (by norm_num) hn)).2.1 u).trans_eq (energy_norm_sq h hb u)

def l2Pair (h : IsOpen Ω) (u z : H10 h) := inner ℝ (H10.toL2 h u) (H10.toL2 h z)

theorem l2Pair_eq_integral (h : IsOpen Ω) (u z : H10 h) :
    l2Pair h u z = ∫ x in Ω, H10.toL2 h u x * H10.toL2 h z x := by
  rw [l2Pair,L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  exact mul_comm _ _

/-- The weak Dirichlet form minus the constant potential. -/
def quadratic (h : IsOpen Ω) (lam : ℝ) (u z : H10 h) : ℝ :=
  form h u z - lam * l2Pair h u z

def functional (h : IsOpen Ω) (lam : ℝ) (u : H10 h) : ℝ :=
  quadratic h lam u u / 2 - mass h u / 6

theorem quadratic_self (h : IsOpen Ω) (lam : ℝ) (u : H10 h) :
    quadratic h lam u u = form h u u - lam*‖H10.toL2 h u‖^2 := by
  rw [quadratic,l2Pair,real_inner_self_eq_norm_sq]

/-- Positive coercivity constant `1−λ/λ₁`. -/
theorem coercive (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hn : Ω.Nonempty)
    {lam : ℝ} (hl : 0 ≤ lam) (u : H10 h) :
    (1-lam/first h hb hn)*form h u u ≤ quadratic h lam u u := by
  have hf := first_pos h hb hn
  have hray := mul_le_mul_of_nonneg_left (rayleigh h hb hn u) (div_nonneg hl hf.le)
  rw [quadratic_self]
  have hid : lam/first h hb hn * (first h hb hn * ‖H10.toL2 h u‖^2) = lam*‖H10.toL2 h u‖^2 := by
    field_simp [hf.ne']
  nlinarith only [hray,hid]

theorem continuous_functional (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (lam : ℝ) :
    Continuous (functional h lam) := by
  have hh := (continuous_action h hb).sub (((H10.toL2 h).continuous.norm.pow 2).const_mul (lam/2))
  exact hh.congr fun u => by dsimp [functional,action]; rw [quadratic_self]; ring

/-- No boundedness assumption on the PS sequence is needed when `λ<λ₁`. -/
theorem bounded_of_residual (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hn : Ω.Nonempty)
    {lam : ℝ} (hl : 0 ≤ lam) (hfirst : lam < first h hb hn) {u : ℕ → H10 h} {c : ℝ}
    (hc : Tendsto (fun n => functional h lam (u n)) atTop (𝓝 c))
    {δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0))
    (hr : ∀ n (z : H10 h), |quadratic h lam (u n) z - nonlinear h (u n) z| ≤ δ n*Real.sqrt (form h z z)) :
    ∃ B : ℝ≥0, ∀ n, form h (u n) (u n) ≤ (B:ℝ)^2 := by
  let a := 1-lam/first h hb hn
  have ha : 0 < a := sub_pos.mpr ((div_lt_one (first_pos h hb hn)).mpr hfirst)
  obtain ⟨M,hM,hj⟩ := (Metric.isBounded_range_of_tendsto _ hc).exists_pos_norm_le
  obtain ⟨N,hN,hdn⟩ := (Metric.isBounded_range_of_tendsto _ hd).exists_pos_norm_le
  let R := max 1 ((3*M+N)/a)
  have hR : 0 ≤ R := zero_le_one.trans (le_max_left _ _)
  refine ⟨⟨R,hR⟩,fun n => ?_⟩
  let x := Real.sqrt (form h (u n) (u n))
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx : x^2 = form h (u n) (u n) := Real.sq_sqrt ((sq_nonneg _).trans_eq (energy_norm_sq h hb _))
  have hjn : functional h lam (u n) ≤ M := (le_abs_self _).trans (hj _ ⟨n,rfl⟩)
  have hdn' : δ n ≤ N := (le_abs_self _).trans (hdn _ ⟨n,rfl⟩)
  have hrn := (abs_le.mp (hr n (u n))).1
  rw [nonlinear_self] at hrn
  have hkin : a*x^2 ≤ 3*M + N*x/2 := by
    have hco := coercive h hb hn hl (u n)
    change a * form h (u n) (u n) ≤ _ at hco
    change -(δ n*x) ≤ _ at hrn
    dsimp only [functional] at hjn
    rw [hx]
    nlinarith only [hco,hrn,hjn,mul_le_mul_of_nonneg_right hdn' hx0]
  have hxb : x ≤ R := by
    by_cases h1 : x ≤ 1
    · exact h1.trans (le_max_left _ _)
    have hh : a*x*x ≤ (3*M+N)*x := by
      nlinarith only [hkin,mul_nonneg hM.le (sub_nonneg.mpr (le_of_not_ge h1)),mul_nonneg hN.le hx0]
    have hh' : a*x ≤ 3*M+N := le_of_mul_le_mul_right hh (lt_trans zero_lt_one (lt_of_not_ge h1))
    exact ((le_div_iff₀ ha).mpr ((mul_comm _ _).trans_le hh')).trans (le_max_right _ _)
  exact hx ▸ (sq_le_sq₀ hx0 hR).mpr hxb

end PDELib.Variational.BrezisNirenberg
