import PDELibNextR13.Bubble.PolarDifferential

/-!
# Compact logarithmic-polar chart tests from genuine physical annuli

Original private PDELib R13 proofs, 2026. A physical test supported between two
positive radii pulls back to a bounded radial strip. An actual compact angular
cutoff then gives a genuine joint compact C² test. The support and smoothness
conditions needed by weak identities are proved from physical data. No weak
PDE or center-removability conclusion is assumed or asserted here.
Inherited PDELib/Mathlib authorship and private-use notices are retained.
-/
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace PDELibNextR13.PolarSupport
open PDELibNextR13.PolarDifferential

/-- Logarithmic radius of a positive physical radius. -/
def logRadius (δ r : ℝ) : ℝ := Real.log (r/δ)

theorem radius_logRadius {δ r : ℝ} (hδ : 0<δ) (hr : 0<r) :
    δ*Real.exp (logRadius δ r)=r := by
  rw [logRadius, Real.exp_log (div_pos hr hδ)]
  field_simp

theorem point_distance {δ : ℝ} (hδ : 0<δ) (ξ : ℂ) (t θ : ℝ) :
    ‖point δ ξ t θ-ξ‖=δ*Real.exp t := by
  rw [point_eq_circlePoint]
  exact PDELibNextR8.FourierSource.circle_distance hδ ξ t θ

/-- The actual physical annulus determines finite logarithmic support bounds. -/
theorem pullback_radial_support {δ r₀ r₁ : ℝ} (hδ : 0<δ)
    (hr₀ : 0<r₀) (hr₁ : 0<r₁) (ξ : ℂ) (f : ℂ → ℝ)
    (hf : tsupport f ⊆ {x | r₀≤‖x-ξ‖ ∧ ‖x-ξ‖≤r₁}) :
    tsupport (pullback δ ξ f) ⊆
      {z : ℝ × ℝ | logRadius δ r₀≤z.1 ∧ z.1≤logRadius δ r₁} := by
  intro z hz
  have H := hf (tsupport_comp_subset_preimage f (point_contDiff δ ξ (n:=0)).continuous hz)
  change r₀≤‖point δ ξ z.1 z.2-ξ‖ ∧ ‖point δ ξ z.1 z.2-ξ‖≤r₁ at H
  rw [point_distance hδ] at H
  have L := radius_logRadius hδ hr₀
  have U := radius_logRadius hδ hr₁
  constructor
  · apply Real.exp_le_exp.mp
    apply (mul_le_mul_iff_right₀ hδ).mp
    simpa only [L] using H.1
  · apply Real.exp_le_exp.mp
    apply (mul_le_mul_iff_right₀ hδ).mp
    simpa only [U] using H.2

/-- A chart test made from an actual physical test and angular cutoff. -/
def chartTest (δ : ℝ) (ξ : ℂ) (f : ℂ → ℝ) (η : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  η z.2*pullback δ ξ f z

theorem chartTest_contDiff (δ : ℝ) (ξ : ℂ) {f : ℂ → ℝ} {η : ℝ → ℝ}
    {n : ℕ∞ω} (hf : ContDiff ℝ n f) (hη : ContDiff ℝ n η) :
    ContDiff ℝ n (chartTest δ ξ f η) :=
  (hη.comp contDiff_snd).mul (pullback_contDiff δ ξ hf)

theorem chartTest_support {δ r₀ r₁ a b : ℝ} (hδ : 0<δ)
    (hr₀ : 0<r₀) (hr₁ : 0<r₁) (ξ : ℂ) (f : ℂ → ℝ) (η : ℝ → ℝ)
    (hf : tsupport f ⊆ {x | r₀≤‖x-ξ‖ ∧ ‖x-ξ‖≤r₁})
    (hη : tsupport η ⊆ Icc a b) :
    tsupport (chartTest δ ξ f η) ⊆
      Icc (logRadius δ r₀,a) (logRadius δ r₁,b) := by
  intro z hz
  have H : z∈tsupport (pullback δ ξ f) := tsupport_mul_subset_right hz
  have K : z∈tsupport (fun w : ℝ × ℝ => η w.2) := tsupport_mul_subset_left hz
  have L := pullback_radial_support hδ hr₀ hr₁ ξ f hf H
  have M := hη (tsupport_comp_subset_preimage η continuous_snd K)
  exact ⟨⟨L.1,M.1⟩,⟨L.2,M.2⟩⟩

/-- The joint chart test has true compact support, established from an actual
physical annulus and finite angular support. -/
theorem chartTest_compact {δ r₀ r₁ a b : ℝ} (hδ : 0<δ)
    (hr₀ : 0<r₀) (hr₁ : 0<r₁) (ξ : ℂ) (f : ℂ → ℝ) (η : ℝ → ℝ)
    (hf : tsupport f ⊆ {x | r₀≤‖x-ξ‖ ∧ ‖x-ξ‖≤r₁})
    (hη : tsupport η ⊆ Icc a b) : HasCompactSupport (chartTest δ ξ f η) :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
    (chartTest_support hδ hr₀ hr₁ ξ f η hf hη)

theorem point_periodic (δ : ℝ) (ξ : ℂ) (t : ℝ) :
    Function.Periodic (point δ ξ t) (2*Real.pi) := by
  intro θ
  simp only [point,ray,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem pullback_periodic (δ : ℝ) (ξ : ℂ) (f : ℂ → ℝ) (t : ℝ) :
    Function.Periodic (fun θ => pullback δ ξ f (t,θ)) (2*Real.pi) := by
  intro θ
  change f (point δ ξ t (θ+2*Real.pi))=f (point δ ξ t θ)
  rw [point_periodic]

/-- A genuine compact physical support avoiding the center automatically lies
in some positive annulus. No radial support hypothesis has to be guessed. -/
theorem physical_annulus {f : ℂ → ℝ} (hf : HasCompactSupport f) {ξ : ℂ}
    (hξ : ξ∉tsupport f) :
    ∃ r₀ r₁ : ℝ, 0<r₀ ∧ 0<r₁ ∧
      tsupport f ⊆ {x | r₀≤‖x-ξ‖ ∧ ‖x-ξ‖≤r₁} := by
  obtain ⟨r₀,hr₀,hinner⟩ := Metric.isOpen_iff.mp (isClosed_tsupport f).isOpen_compl ξ hξ
  obtain ⟨r₁,hr₁,houter⟩ := hf.isBounded.subset_closedBall_lt 0 ξ
  refine ⟨r₀,r₁,hr₀,hr₁,?_⟩
  intro x hx
  constructor
  · by_contra H
    have hi : x∈Metric.ball ξ r₀ := by
      rw [Metric.mem_ball,dist_eq_norm]
      exact lt_of_not_ge H
    exact hinner hi hx
  · simpa only [Metric.mem_closedBall,dist_eq_norm] using houter hx

/-- Every compact physical test supported away from the center gives a genuine
compact joint test after any compact angular cutoff. -/
theorem chartTest_compact_of_physical {δ : ℝ} (hδ : 0<δ) (ξ : ℂ)
    {f : ℂ → ℝ} {η : ℝ → ℝ} (hf : HasCompactSupport f)
    (hξ : ξ∉tsupport f) (hη : HasCompactSupport η) :
    HasCompactSupport (chartTest δ ξ f η) := by
  obtain ⟨r₀,r₁,hr₀,hr₁,hfann⟩ := physical_annulus hf hξ
  obtain ⟨R,hR⟩ := hη.isBounded.subset_closedBall (0:ℝ)
  apply chartTest_compact hδ hr₀ hr₁ ξ f η hfann (a:=-R) (b:=R)
  intro x hx
  have H : |x|≤R := by simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using hR hx
  exact abs_le.mp H

/-- Physical support in the contained disk gives exactly the upper radial
support bound required by the actual Green inverse weak identity. -/
theorem chartTest_cylinder {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ)
    (f : ℂ → ℝ) (η : ℝ → ℝ)
    (hf : tsupport f ⊆ Metric.closedBall ξ (δ*Real.exp T)) :
    tsupport (chartTest δ ξ f η) ⊆ {z : ℝ × ℝ | z.1≤T} := by
  intro z hz
  have H : z∈tsupport (pullback δ ξ f) := tsupport_mul_subset_right hz
  have K := hf (tsupport_comp_subset_preimage f (point_contDiff δ ξ (n:=0)).continuous H)
  simp only [Metric.mem_closedBall,dist_eq_norm] at K
  rw [point_distance hδ] at K
  exact Real.exp_le_exp.mp ((mul_le_mul_iff_right₀ hδ).mp K)

end PDELibNextR13.PolarSupport
