module
public import PDELibNextR3.Elliptic.EuclideanGreenPole
public import PDELibNextR3.Elliptic.GreenHarmonicLift
public import PDELib.External.OpenAI.Analysis.PDE.Weak.Elliptic.CutoffExistence

/-! # A Dirichlet Green pole on every bounded Euclidean open set, d ≥ 3
The singular piece is supported in the physical domain and the correction
is an actual H¹₀ function. The negative Laplacian of their difference is
evaluation at the chosen point. No boundary regularity or Green kernel is
assumed. Private research. The cutoff and Newton calculus use OpenAI/math;
the compact-test integration by parts is from DifferentialGeometry. -/
@[expose] public noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped Topology
open PDELib.FunctionSpaces.Sobolev PDELib.External.OpenAI.Analysis.PDE.Schauder
open PDELib.External.DifferentialGeometry.Analysis
namespace PDELib.Elliptic.DirichletGreen
open NewtonPotential GreenHarmonicLift
variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "X" => EuclideanSpace ℝ (Fin d)

theorem integrable_pole_test (hd : 1 ≤ d) (a : X) {k : X → ℝ}
    (hk : Continuous k) (hc : HasCompactSupport k) :
    Integrable (fun x => pole a x * k x) := by
  let F (x : X) := pole a x * k x
  change Integrable F
  apply ((volume.measurePreserving_sub_left a).integrable_comp_emb
    (Homeomorph.subLeft a).toMeasurableEquiv.measurableEmbedding (g := F)).mp
  have h := (newtonianPotential_integrable hd k hk hc a).const_mul (coefficient d)
  simpa [Function.comp_def,F,pole,newtonianKernel_eq_norm_rpow,mul_assoc] using h

theorem exists_pole (hd : 3 ≤ d) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {a : X} (ha : a ∈ Ω) :
    ∃ (θ : X → ℝ) (u : H10 hΩ),
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ω ∧
      (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧ θ =ᶠ[𝓝 a] (fun _ => 1) ∧
      ∀ φ : H1Test Ω, (∫ x in Ω, (θ x * pole a x - H10.toL2 hΩ u x) *
        (-Laplacian.laplacian φ.toFun x)) = φ.toFun a := by
  obtain ⟨θ,U,hU,haU,_,hθ,hc,hs,hbθ,hone⟩ :=
    PDELib.External.OpenAI.Analysis.PDE.Weak.exists_cutoff_with_open_plateau hΩ ha
  have hp : θ =ᶠ[𝓝 a] (fun _ => 1) := by
    filter_upwards [hU.mem_nhds haU] with y hy using hone y hy
  let g := fun x => (1 - θ x) * pole a x
  have hg : ContDiff ℝ 2 g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases eq_or_ne x a with rfl | h
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [hp] with z hz
      simp [g,show θ z = 1 from hz]
    · exact (contDiffAt_const.sub (hθ.of_le (by simp)).contDiffAt).mul (pole_harmonic h).1
  obtain ⟨u,hu⟩ := harmonic_lift hΩ hb (by omega) hg
  refine ⟨θ,u,hθ,hc,hs,hbθ,hp,fun φ => ?_⟩
  let D := Laplacian.laplacian φ.toFun
  have hφ : ContDiff ℝ 2 φ.toFun := φ.smooth.of_le (by simp)
  have hD : Continuous D := continuous_iff_continuousAt.mpr fun _ => hφ.contDiffAt.continuousAt_laplacian
  have hsD : tsupport D ⊆ tsupport φ.toFun := tsupport_laplacian_subset _
  have hcD : HasCompactSupport D := φ.compact.of_isClosed_subset (isClosed_tsupport D) hsD
  have hn : IntegrableOn (fun x => pole a x * (-D x)) Ω :=
    (integrable_pole_test (by omega : 1 ≤ d) a hD.neg hcD.neg).integrableOn
  have hreg : (∫ x in Ω, (g x + H10.toL2 hΩ u x) * D x) = 0 := hu φ
  have hbase : (∫ x in Ω, pole a x * (-D x)) = φ.toFun a := by
    calc
      _ = ∫ x, pole a x * (-D x) := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        rw [image_eq_zero_of_notMem_tsupport (f := D) (fun ht => hx (φ.support_subset (hsD ht)))]
        simp
      _ = _ := pole_pairing hd hφ φ.compact a
  have hi : IntegrableOn (fun x => (g x + H10.toL2 hΩ u x) * D x) Ω :=
    ((continuous_memLp hb hg.continuous).add (Lp.memLp (H10.toL2 hΩ u))).integrable_mul (continuous_memLp hb hD)
  calc
    _ = ∫ x in Ω, pole a x * (-D x) + (g x + H10.toL2 hΩ u x) * D x := by
      apply integral_congr_ae
      filter_upwards with x
      dsimp only [g,D]
      ring
    _ = _ := by rw [integral_add hn hi, hbase, hreg, add_zero]

end PDELib.Elliptic.DirichletGreen
