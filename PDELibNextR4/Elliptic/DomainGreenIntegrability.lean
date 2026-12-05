module
public import PDELibNextR3.Elliptic.DirichletGreenPole
public import PDELib.FunctionSpaces.Sobolev.CriticalEmbedding
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # Subcritical integrability of a Dirichlet Green pole on a bounded open set
For each physical point the same normalized Green function belongs to every
L^q below d/(d−2). This includes dimensions four through six where the
Newton pole need not lie in L². The regular correction is placed in the
energy critical space by the zero-trace Sobolev inequality.
Original private PDELib proof. Power integration is from Mathlib, the
energy embedding and the Green pole from the credited PDELib modules. -/
@[expose] public noncomputable section
open Set MeasureTheory InnerProductSpace
open PDELib.FunctionSpaces.Sobolev
namespace PDELib.Elliptic.DomainGreenIntegrability
open NewtonPotential
variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "X" => EuclideanSpace ℝ (Fin d)

theorem newton_mem (hd : 3 ≤ d) (hb : Bornology.IsBounded Ω) (a : X)
    {q : ℝ} (hpos : 0 < q) (hq : q < (d:ℝ)/((d:ℝ)-2)) :
    MemLp (pole a) (ENNReal.ofReal q) (volume.restrict Ω) := by
  have hdim : (2:ℝ) < d := by exact_mod_cast (by omega : 2 < d)
  have hden := sub_pos.mpr hdim
  have hpow := (lt_div_iff₀ hden).mp hq
  let α := ((d:ℝ)-2)*q
  let W (x : X) : ℝ := ‖x‖ ^ (-α)
  have hW : LocallyIntegrable W volume := by
    apply locallyIntegrable_of_norm_le_rpow (μ := volume) (C := 1) (α := α)
      (hdim := by simpa only [finrank_euclideanSpace_fin] using (show 1 ≤ d by omega))
      (hα := by rw [finrank_euclideanSpace_fin]; simpa only [α,mul_comm] using hpow)
    · filter_upwards with x
      simp [W,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    · exact (continuous_norm.measurable.pow_const (-α)).aestronglyMeasurable
  let e := Homeomorph.subLeft a
  have hmap : Measure.map e volume = volume := (volume.measurePreserving_sub_left a).map_eq
  have ht := (locallyIntegrable_map_homeomorph (f := W) (μ := volume) e).mp (by rwa [hmap])
  have hloc := (ht.integrableOn_isCompact hb.isCompact_closure).mono_set subset_closure
  let F (x : X) : ℝ := ‖a-x‖ ^ (2-(d:ℝ))
  have hF : AEStronglyMeasurable F (volume.restrict Ω) :=
    ((continuous_const.sub continuous_id).norm.measurable.pow_const (2-(d:ℝ))).aestronglyMeasurable
  have hz : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  have hf : MemLp F (ENNReal.ofReal q) (volume.restrict Ω) := by
    apply (memLp_norm_rpow_iff (p := ENNReal.ofReal q) hF hz ENNReal.ofReal_ne_top).mp
    rw [ENNReal.div_self hz ENNReal.ofReal_ne_top,memLp_one_iff_integrable]
    apply hloc.congr
    filter_upwards with x
    symm
    change ‖‖a-x‖^(2-(d:ℝ))‖ ^ (ENNReal.ofReal q).toReal = ‖a-x‖^(-α)
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ENNReal.toReal_ofReal hpos.le,← Real.rpow_mul (norm_nonneg _)]
    congr 1
    dsimp [α]
    ring
  apply (hf.const_mul (coefficient d)).ae_eq
  filter_upwards with x
  simp only [pole,F,norm_sub_rev x a]

/-- One domain Green pole works for every strictly subcritical integrability
exponent. The pole identity uses the physical Euclidean volume and −Δ. -/
theorem exists_green (hd : 3 ≤ d) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {a : X} (ha : a ∈ Ω) :
    ∃ G : X → ℝ,
      (∀ q : ℝ, 1 ≤ q → q < (d:ℝ)/((d:ℝ)-2) → MemLp G (ENNReal.ofReal q) (volume.restrict Ω)) ∧
      (∀ φ : H1Test Ω, (∫ x in Ω, G x * (-Laplacian.laplacian φ.toFun x)) = φ.toFun a) := by
  obtain ⟨θ,u,hθ,_,_,hθb,_,hpair⟩ := DirichletGreen.exists_pole hd hΩ hb ha
  refine ⟨fun x => θ x*pole a x-H10.toL2 hΩ u x,?_,hpair⟩
  intro q hpos hq
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hdim : (2:ℝ) < d := by exact_mod_cast (by omega : 2 < d)
  let : NeZero d := ⟨by omega⟩
  have hu : MemW01p (ENNReal.ofReal 2) (H10.toL2 hΩ u) Ω := by simpa using u.memH01 hΩ
  have he := hu.memLp_critical hΩ (by norm_num) hdim
  have hcompare : q ≤ (d:ℝ)*2/((d:ℝ)-2) :=
    hq.le.trans (div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr hdim.le))
  have hp := newton_mem hd hb a (zero_lt_one.trans_le hpos) hq
  have hcut : MemLp (fun x => θ x*pole a x) (ENNReal.ofReal q) (volume.restrict Ω) := by
    apply hp.of_le (hθ.continuous.aestronglyMeasurable.mul hp.aestronglyMeasurable)
    filter_upwards with x
    change ‖θ x * pole a x‖ ≤ ‖pole a x‖
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hθb x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hθb x).2
  exact hcut.sub (he.mono_exponent (ENNReal.ofReal_le_ofReal hcompare))

end PDELib.Elliptic.DomainGreenIntegrability
