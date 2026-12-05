module

public import PDELib.External.OpenAI.Analysis.PDE.Elliptic.HarnackScaling
public import PDELib.External.OpenAI.Analysis.PDE.Elliptic.LinearCalculus
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! Strong maximum principle for a classical uniformly elliptic trace operator
on a connected open set. The proof derives the local zero set from weak Harnack. -/
public section
noncomputable section
open Set Filter Metric BoxIntegral MeasureTheory
open scoped Topology ENNReal
namespace PDELib.Elliptic.StrongMaximum
open PDELib.External.OpenAI.Analysis.PDE.Elliptic
variable {ι : Type*} [Fintype ι] [Nonempty ι]
local notation "E" => EuclideanSpace ℝ ι

private theorem zero_on_ball (B : Box ι) {R lam L : ℝ} (hR : 0 < R)
    (hw : ∀ i, B.upper i - B.lower i = 2 * R)
    (A : E → E →L[ℝ] E) (u : E → ℝ) (hu : ContDiff ℝ 2 u) (hlam : 0 < lam) (hL : 0 < L)
    (h₀ : ∀ x ∈ closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), 0 ≤ u x)
    (hlo : ∀ x ∈ closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
      lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (hhi : ∀ x ∈ closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ∀ v,
      inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2)
    (hLu : ∀ x ∈ ball (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R), ellipticTrace A u x ≤ 0)
    (hz : u (cubeCenter B) = 0) : ∀ x ∈ ball (cubeCenter B) R, u x = 0 := by
  obtain ⟨p,C,hp,_,hH⟩ := uniform_weak_harnack_at_level (ι := ι) hlam hL
  have hb := ball_subset_euclideanBox B hw
  let f := fun x => ENNReal.ofReal (u x) ^ p
  have hm : Measurable f := by
    exact (ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp hu.continuous)).measurable
  have hv : volume (euclideanBox B) ≠ ∞ := by
    rw [volume_euclideanBox]
    exact (measure_mono (B.coe_subset_Icc : (B : Set (ι → ℝ)) ⊆ Set.Icc B.lower B.upper)).trans_lt isCompact_Icc.measure_lt_top |>.ne
  have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal (C * t ^ p) * volume (euclideanBox B))
      (𝓝[>] 0) (𝓝 0) := by
    have ht : Continuous (fun t : ℝ => ENNReal.ofReal (C*t^p) * volume (euclideanBox B)) :=
      (ENNReal.continuous_mul_const hv).comp
        (ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_rpow_const hp.le)))
    simpa [Real.zero_rpow hp.ne'] using (ht.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hzero : (∫⁻ x in euclideanBox B, f x) = 0 := by
    apply le_antisymm _ zero_le
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hH B R t hR ht hw A u hu h₀ hlo hhi hLu
      ⟨cubeCenter B, hb (mem_ball_self hR), hz ▸ ht.le⟩
  have ha := (lintegral_eq_zero_iff hm).mp hzero
  have ha' := ae_restrict_of_ae_restrict_of_subset hb ha
  have hcard : 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsub : ball (cubeCenter B) R ⊆ closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R) :=
    fun x hx => (mem_ball.mp hx).le.trans (by nlinarith)
  have he : u =ᵐ[volume.restrict (ball (cubeCenter B) R)] (fun _ => (0:ℝ)) := by
    filter_upwards [ha', ae_restrict_mem isOpen_ball.measurableSet] with x hx hmem
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp ((ENNReal.rpow_eq_zero_iff_of_pos hp).mp hx))
      (h₀ _ (hsub hmem))
  exact Measure.eqOn_open_of_ae_eq he isOpen_ball hu.continuous.continuousOn continuousOn_const

/-- A nonnegative supersolution vanishing at one interior point vanishes on the
whole open connected set. The C² function is defined on the ambient space;
ellipticity and the PDE inequality are needed only in Ω. -/
theorem strong_minimum {Ω : Set E} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (A : E → E →L[ℝ] E) (u : E → ℝ) (hu : ContDiff ℝ 2 u) {lam L : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (hnn : ∀ x ∈ Ω, 0 ≤ u x)
    (hlo : ∀ x ∈ Ω, ∀ v, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (hhi : ∀ x ∈ Ω, ∀ v, inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2)
    (hLu : ∀ x ∈ Ω, ellipticTrace A u x ≤ 0) {x₀ : E} (hx₀ : x₀ ∈ Ω) (hzero : u x₀ = 0) :
    ∀ x ∈ Ω, u x = 0 := by
  let Z : Set E := Ω ∩ {x | u x = 0}
  have hZ : IsOpen Z := by
    apply Metric.isOpen_iff.mpr
    intro z hz
    obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hΩ z hz.1
    let d : ℝ := Fintype.card ι
    have hd : 0 < d := by dsimp [d]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
    let R := δ / (16*d)
    have hR : 0 < R := div_pos hδ (by positivity)
    have hsize : 8*d*R < δ := by dsimp [R]; field_simp; nlinarith
    let B : Box ι := ⟨fun i => z i - R, fun i => z i + R, fun i => by linarith⟩
    have hc : cubeCenter B = z := by ext i; change (z i - R + (z i + R)) / 2 = z i; ring
    have hw (i : ι) : B.upper i - B.lower i = 2*R := by change z i + R - (z i - R) = _; ring
    have hs : closedBall (cubeCenter B) (8 * (Fintype.card ι : ℝ) * R) ⊆ Ω := by
      rw [hc]
      exact fun x hx => hball (lt_of_le_of_lt (mem_closedBall.mp hx) hsize)
    have hz' := zero_on_ball B hR hw A u hu hlam hL (fun x hx => hnn x (hs hx))
      (fun x hx => hlo x (hs hx)) (fun x hx => hhi x (hs hx))
      (fun x hx => hLu x (hs (ball_subset_closedBall hx))) (hc ▸ hz.2)
    rw [hc] at hz'
    have hone : 1 ≤ d := by dsimp [d]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
    refine ⟨R,hR,fun x hx => ⟨hball ?_,hz' x hx⟩⟩
    exact (mem_ball.mp hx).trans_le (by nlinarith)
  have hclosed : closure Z ⊆ {x | u x = 0} := closure_minimal inter_subset_right
    (isClosed_eq hu.continuous continuous_const)
  have hfull := hconn.subset_of_closure_inter_subset hZ ⟨x₀,hx₀,hx₀,hzero⟩
    (fun _ hx => ⟨hx.2,hclosed hx.1⟩)
  exact fun x hx => (hfull hx).2

theorem strong_maximum {Ω : Set E} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (A : E → E →L[ℝ] E) (u : E → ℝ) (hu : ContDiff ℝ 2 u) {lam L : ℝ}
    (hlam : 0 < lam) (hL : 0 < L)
    (hlo : ∀ x ∈ Ω, ∀ v, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (hhi : ∀ x ∈ Ω, ∀ v, inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2)
    (hLu : ∀ x ∈ Ω, 0 ≤ ellipticTrace A u x) {x₀ : E} (hx₀ : x₀ ∈ Ω)
    (hmax : ∀ x ∈ Ω, u x ≤ u x₀) : ∀ x ∈ Ω, u x = u x₀ := by
  have h := strong_minimum hΩ hconn A (fun x => u x₀ - u x) (contDiff_const.sub hu)
    hlam hL (fun x hx => sub_nonneg.mpr (hmax x hx)) hlo hhi (fun x hx => by
      rw [ellipticTrace_const_sub A hu]; exact neg_nonpos.mpr (hLu x hx)) hx₀ (sub_self _)
  exact fun x hx => (sub_eq_zero.mp (h x hx)).symm
end PDELib.Elliptic.StrongMaximum
