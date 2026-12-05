import PDELibNextR34.Bubble.MomentLimit
import PDELibNextR34.Bubble.MomentRescaling
import PDELibNextR34.Bubble.BlowupExhaustion

/-!
# Moving-centre physical Jacobi sequences have zero orthogonal blow-up limits

Original private PDELib R34 proofs by OpenAI Codex /root, 2026.
Starts with the actual weak PDE at the moving physical centre and the original
physical moments. Derives the rescaled PDE, domain exhaustion, moment passage,
and elimination of the complete bounded continuous limiting kernel. Convergence
of a chosen subsequence remains explicit in this interface; extraction is
provided separately. No far-field estimate or uniform right inverse is claimed.
Retain inherited PDELib, DifferentialGeometry and Mathlib notices.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PDELibNextR34.BlowupKernelLimit
open WeakLimit WeakRescaling MomentRescaling MomentLimit
open PDELibNextR28.BubbleMomentModes
open PDELibNextR28.EnergyJacobi (coefficient coefficient_continuous coefficient_nonneg)

theorem unit_coefficient_bound (x : ℂ) : |coefficient 1 0 x| ≤ 8 := by
  rw [abs_of_nonneg (coefficient_nonneg 1 0 x)]
  simp only [coefficient,one_pow,mul_one,sub_zero]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<(1+‖x‖^2)^2)).2
  nlinarith [sq_nonneg ‖x‖,sq_nonneg (‖x‖^2)]

theorem unit_coefficient_eq (x : ℂ) : coefficient 1 0 x =
    Real.exp (PDELibNextR7.MovingProjection.wholeBubble (1^2) 0 x) := by
  rw [PDELibNextR7.MovingProjection.wholeBubble_density (by norm_num : (0:ℝ)<1^2)]
  rfl

/-- The actual physical fields need no common centre, no nesting of domains,
and no outer trace condition. Only the rescaled source and original moments
vanish in the limit. Compactness is not silently inserted as a hypothesis. -/
theorem zero_of_convergent_blowup
    {δ : ℕ → ℝ} {ξ : ℕ → ℂ} {Ω : ℕ → Set ℂ} {u F : ℕ → ℂ → ℝ}
    {v : ℂ → ℝ} {r M : ℝ}
    (hδ : ∀ n,0<δ n) (hr : 0<r) (tδ : Tendsto δ atTop (𝓝 0))
    (hball : ∀ n,Metric.ball (ξ n) r ⊆ Ω n)
    (hu : ∀ n,Continuous (u n)) (hF : ∀ n,Continuous (F n))
    (hb : ∀ n x,|u n x|≤M)
    (bF : LocallyBounded (fun n y => δ n^2*blowup (δ n) (ξ n) (F n) y))
    (hv : Continuous v)
    (tu : ∀ y,Tendsto (fun n => blowup (δ n) (ξ n) (u n) y) atTop (𝓝 (v y)))
    (tF : ∀ y,Tendsto (fun n => δ n^2*blowup (δ n) (ξ n) (F n) y) atTop (𝓝 0))
    (hw : ∀ n,PDELibNextR22.SmoothWeakEquation.C2WeakOn (Ω n) (u n)
      (coefficient (δ n) (ξ n)) (F n))
    (hm : ∀ i : Fin 3,Tendsto (fun n => ∫ x,weight (δ n) (ξ n) i x*u n x)
      atTop (𝓝 0)) : v=0 := by
  apply kernel_limit_zero (by norm_num : (0:ℝ)<1) (0:ℂ)
    (BlowupExhaustion.exhausts hδ hr tδ hball)
    (fun n => blowup_continuous (hu n) _ _)
    (fun _ => coefficient_continuous (by norm_num) 0)
    (fun n => continuous_const.mul (blowup_continuous (hF n) _ _))
    (fun n y => hb n (affine (δ n) (ξ n) y))
    (locallyBounded_of_bound (by norm_num : (0:ℝ)≤8) (fun _ => unit_coefficient_bound))
    bF hv tu
    (fun y => by simpa only [unit_coefficient_eq] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => coefficient 1 0 y) atTop
        (𝓝 (coefficient 1 0 y)))) tF
    (fun n => jacobi_c2WeakOn_blowup (hδ n) (ξ n) (hw n))
  intro i
  simpa only [integral_weight_blowup (hδ _)] using hm i

end PDELibNextR34.BlowupKernelLimit
