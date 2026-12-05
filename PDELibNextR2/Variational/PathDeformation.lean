module
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.Tactic

/-! # Uniform descent at all maxima of an individual path
Near a maximizing parameter use the directional derivative. At every other
parameter the strict gap to the path height suffices. Compactness makes the
step length uniform, even when the energy derivative is only continuous. -/
@[expose] public noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace PDELib.Variational.PathDeformation
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A continuous variation with strictly descending derivative at every maximum
gives a uniform linear decrease for all sufficiently small positive steps. -/
theorem uniform_descent (J : H → ℝ) (hJ : ContDiff ℝ 1 J) {γ V : X → H}
    (hγ : Continuous γ) (hV : Continuous V) {M c : ℝ}
    (hmax : ∀ t, J (γ t) ≤ M) (hm : ∀ t, J (γ t) = M → fderiv ℝ J (γ t) (V t) < -c) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ t, J (γ t + s • V t) + c*s ≤ M := by
  let v (z : ℝ × (unitInterval × X)) := γ z.2.2 + ((z.2.1 : ℝ) * z.1) • V z.2.2
  have hγ' : Continuous (fun z : ℝ × (unitInterval × X) => γ z.2.2) :=
    hγ.comp (continuous_snd.comp continuous_snd)
  have hV' : Continuous (fun z : ℝ × (unitInterval × X) => V z.2.2) :=
    hV.comp (continuous_snd.comp continuous_snd)
  have hr : Continuous (fun z : ℝ × (unitInterval × X) => (z.2.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hv : Continuous v := hγ'.add ((hr.mul continuous_fst).smul hV')
  have hD : Continuous (fun z : ℝ × (unitInterval × X) => fderiv ℝ J (v z) (V z.2.2)) :=
    ((hJ.continuous_fderiv one_ne_zero).comp hv).clm_apply hV'
  have hstep : Continuous (fun z : ℝ × (unitInterval × X) => J (γ z.2.2 + z.1 • V z.2.2) + c*z.1) :=
    (hJ.continuous.comp (hγ'.add (continuous_fst.smul hV'))).add (continuous_const.mul continuous_fst)
  have hall := (isCompact_univ (X := unitInterval × X)).eventually_forall_of_forall_eventually
    (x₀ := (0:ℝ)) (P := fun s t => J (γ t.2 + s • V t.2) + c*s < M ∨
      fderiv ℝ J (v (s,t)) (V t.2) < -c) (by
      intro t _
      rcases (hmax t.2).lt_or_eq with hlt | he
      · exact (hstep.continuousAt.eventually_lt continuousAt_const
          (by simpa using hlt)).mono fun z hz => Or.inl hz
      · exact (hD.continuousAt.eventually_lt continuousAt_const
          (by simpa [v] using hm t.2 he)).mono fun z hz => Or.inr hz)
  filter_upwards [hall.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s h hs
  intro t
  change 0 < s at hs
  by_cases hend : J (γ t + s • V t) + c*s < M
  · exact hend.le
  let f (r : ℝ) := J (γ t + (r*s) • V t)
  have hd (r : ℝ) : HasDerivAt f (s * fderiv ℝ J (γ t + (r*s) • V t) (V t)) r := by
    have harg := (((hasDerivAt_id r).mul_const s).smul_const (V t)).const_add (γ t)
    have hz := ((hJ.differentiable one_ne_zero) (γ t + (r*s) • V t)).hasFDerivAt.comp_hasDerivAt r harg
    simpa only [f,Function.comp_def,id_eq,one_mul,map_smul,smul_eq_mul] using hz
  obtain ⟨r,hr',he⟩ := exists_deriv_eq_slope f zero_lt_one
    (fun r _ => (hd r).continuousAt.continuousWithinAt)
    (fun r _ => (hd r).differentiableAt.differentiableWithinAt)
  have hrI : r ∈ Icc (0:ℝ) 1 := ⟨hr'.1.le,hr'.2.le⟩
  have hgrad := (h (⟨r,hrI⟩,t) (mem_univ _)).resolve_left hend
  change fderiv ℝ J (γ t + (r*s) • V t) (V t) < -c at hgrad
  rw [(hd r).deriv] at he
  simp only [f,one_mul,zero_mul,zero_smul,add_zero,sub_zero,div_one] at he
  linarith [mul_lt_mul_of_pos_left hgrad hs,hmax t]

end PDELib.Variational.PathDeformation
