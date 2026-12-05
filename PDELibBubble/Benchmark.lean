import PDELibBubble.Center
import PDELibBubble.GreenResponse
import PDELibBubble.HalfLine
import PDELibBubble.Robin

/-! Physical Dirichlet branch and single-bubble limits in the load variable. -/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace PDELibBubble.Benchmark
open Disk

theorem scale_tends : Tendsto branchScale (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have H : ContinuousAt branchScale 0 := by
      unfold branchScale
      fun_prop (disch := norm_num)
    simpa [branchScale] using H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  · have E : ∀ᶠ l : ℝ in 𝓝[>] 0, l<2 := (eventually_lt_nhds (by norm_num : (0:ℝ)<2)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,E] with l hl h2
    exact (scale_spec hl h2).1

/-- Exact renormalized inner profile at the physical length scale √a. -/
theorem inner_shape {a : ℝ} (ha : 0<a) (x y : ℝ) :
    profile a (Real.sqrt a*x) (Real.sqrt a*y) - profile a 0 0 =
      -2*Real.log (1+radiusSq x y) := by
  have P : 0<1+radiusSq x y := by unfold radiusSq; positivity
  have H : a+radiusSq (Real.sqrt a*x) (Real.sqrt a*y)=a*(1+radiusSq x y) := by
    simp only [radiusSq,mul_pow,Real.sq_sqrt ha.le];ring
  simp only [profile,H,Real.log_mul ha.ne' P.ne']
  simp [radiusSq];ring

/-- A bound on every punctured closed annulus simultaneously in x,y and a. -/
theorem away_bound {a q x y : ℝ} (ha : 0<a) (hsmall : a≤1) (hq : 0<q)
    (hxy : q≤radiusSq x y) : profile a x y≤2*Real.log 2-2*Real.log q := by
  have A := Real.log_le_log (by positivity : 0<1+a) (by linarith : 1+a≤2)
  have B := Real.log_le_log hq (by linarith : q≤a+radiusSq x y)
  unfold profile
  linarith

theorem mass_tends {R : ℝ} (hR : 0<R) :
    Tendsto (fun l => ∫ r in 0..R, 2*Real.pi*r*
      (l*Real.exp (profile (branchScale l) r 0))) (𝓝[>] 0) (𝓝 (8*Real.pi)) := by
  have H : ContinuousAt (fun a : ℝ => 8*Real.pi*R^2/(a+R^2)) 0 := by
    fun_prop (disch := positivity)
  have V : Tendsto (fun a : ℝ => 8*Real.pi*R^2/(a+R^2)) (𝓝[>] 0) (𝓝 (8*Real.pi)) := by
    simpa [hR.ne'] using H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  apply (V.comp scale_tends).congr'
  have E : ∀ᶠ l : ℝ in 𝓝[>] 0, l<2 := (eventually_lt_nhds (by norm_num : (0:ℝ)<2)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,E] with l hl h2
  obtain ⟨hp,_,eqn⟩ := scale_spec hl h2
  simpa only [Function.comp_apply,eqn] using (mass hp R).symm

/-- One physical solution for every load in (0,2), concentrated only at the origin
as the load decreases to zero, with the normalized mass in any positive-radius subdisk. -/
theorem single_bubble :
    (∀ l ∈ Ioo (0:ℝ) 2, let u := profile (branchScale l)
      (∀ x y, radiusSq x y<1 → -lap u x y=l*Real.exp (u x y)) ∧
      (∀ x y, radiusSq x y=1 → u x y=0)) ∧
    Tendsto (fun l => profile (branchScale l) 0 0) (𝓝[>] 0) atTop ∧
    (∀ x y, 0<radiusSq x y → Tendsto (fun l => profile (branchScale l) x y)
      (𝓝[>] 0) (𝓝 (-2*Real.log (radiusSq x y)))) ∧
    (∀ R ∈ Ioc (0:ℝ) 1, Tendsto (fun l => ∫ r in 0..R, 2*Real.pi*r*
      (l*Real.exp (profile (branchScale l) r 0))) (𝓝[>] 0) (𝓝 (8*Real.pi))) := by
  refine ⟨?_,concentration_peak.comp scale_tends,fun x y h => (outer_limit h).comp scale_tends,
    fun R h => mass_tends h.1⟩
  intro l hl
  obtain ⟨hp,_,eqn⟩ := scale_spec hl.1 hl.2
  exact ⟨fun x y _ => (classical_equation hp x y).trans (by rw [eqn]),fun _ _ h => boundary h⟩

/-- Matched projected correction with homogeneous trace gives a smooth solution to the original PDE. -/
theorem construction {l : ℝ} (hl : 0<l) (h2 : l<2) :
    let a := branchScale l
    let u := DirichletReduction.approx a l
    ContDiff ℝ ⊤ (fun v : ℝ×ℝ => u v.1 v.2) ∧
    (∀ x y, radiusSq x y=1 → u x y=0) ∧
    (∀ x y, -lap u x y=l*Real.exp (u x y)) ∧
    (∀ x y, u x y=profile a x y) := by
  obtain ⟨ha,_,E⟩ := scale_spec hl h2
  have C := (DirichletReduction.root_iff ha hl).2 E.symm
  rw [DirichletReduction.residual_eq ha hl,mul_eq_zero,or_iff_left (Real.exp_ne_zero _),sub_eq_zero] at C
  have V : shotScale (branchScale l) l=branchScale l := by simp [shotScale,E,hl.ne']
  refine ⟨DirichletReduction.smooth ha hl, fun _ _ h => (DirichletReduction.trace h _ _).2,?_,?_⟩
  · intro x y
    have H := DirichletReduction.residual_eq ha hl x y
    rw [C,sub_self,zero_mul] at H
    exact sub_eq_zero.mp H
  · intro x y;rw [DirichletReduction.corrected,V]

end PDELibBubble.Benchmark
