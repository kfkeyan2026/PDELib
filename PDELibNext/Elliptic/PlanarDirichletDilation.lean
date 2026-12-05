module

public import PDELibNext.Elliptic.DirichletDilationExpansion
public import PDELib.FunctionSpaces.Sobolev.PlanarEnergy

/-! # Moving planar Dirichlet eigenvalue / 平面区域伸缩的弱谱
Realization of the sharp Rayleigh constant by the first H¹₀ weak eigenfunction
on arbitrary bounded open subsets of the plane. -/
@[expose] public noncomputable section
set_option maxHeartbeats 1100000
open MeasureTheory Set
open scoped Pointwise
open PDELib.FunctionSpaces.Sobolev PDELib.Operators.CompactEnergySpectrum
namespace PDELib.Elliptic.DirichletDilation
variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- Positive first weak eigenvalue on every nonempty bounded planar open set. -/
theorem planar_principal_weakMode (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    0 < principal Ω ∧ ∃ u : H10 h, H10.toL2 h u ≠ 0 ∧ DirichletSpectrum.WeakMode h (principal Ω) u := by
  let : CompleteSpace (DirichletGradient.Energy h) := DirichletGradient.planarComplete h hb
  let e := DirichletGradient.planarEquiv h hb
  let j := (H10.toL2 h).comp e.symm.toContinuousLinearMap
  have hc : IsCompactOperator j := (H10.isCompactOperator_toL2 h hb).comp_clm _
  have hn : j ≠ 0 := by
    obtain ⟨a,ha⟩ := H10.exists_toL2_ne_zero h hne
    intro he
    have hz : j (e a) = 0 := by rw [he]; rfl
    exact ha (by simpa [j] using hz)
  let c := (‖j‖^2)⁻¹
  obtain ⟨hp, hbound, w, _, hjw, hw⟩ := rayleigh_minimum j hc hn
  let u := e.symm w
  have huv : H10.toL2 h u ≠ 0 := by
    intro hzero
    have hjzero : j w = 0 := hzero
    have z : ‖j w‖ = 0 := by rw [hjzero, norm_zero]
    rw [← hjw, z] at hp
    norm_num at hp
  have weak : DirichletSpectrum.WeakMode h c u := by
    intro v
    rw [← DirichletGradient.planar_form h hb]
    change inner ℝ (e (e.symm w)) (e v) = _
    rw [e.apply_symm_apply, hw, L2.inner_def]
    congr 1
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    change H10.toL2 h (e.symm (e v)) x * H10.toL2 h u x = _
    rw [e.symm_apply_apply, mul_comm]
  have hg := isGreatest h hne
  have hlow : c ≤ principal Ω := hg.2 ((bound_iff h).mpr (fun v => by
    have hv := hbound (e v)
    change c * ‖H10.toL2 h (e.symm (e v))‖^2 ≤ ‖e v‖^2 at hv
    rw [e.symm_apply_apply] at hv
    exact hv))
  have hupper := (bound_iff h).mp hg.1 u
  have hes : ‖DirichletGradient.gradient h u‖^2 = c * ‖H10.toL2 h u‖^2 := by
    change ‖e (e.symm w)‖^2 = c * ‖j w‖^2
    rw [e.apply_symm_apply]
    simpa only [real_inner_self_eq_norm_sq] using hw w
  rw [hes] at hupper
  have eq := le_antisymm ((mul_le_mul_iff_of_pos_right (sq_pos_of_pos (norm_pos_iff.mpr huv))).mp hupper) hlow
  exact eq ▸ ⟨hp,u,huv,weak⟩

/-- Nonzero weak mode on each scaled planar domain at λ(Ω)/r². -/
theorem exists_planar_weakMode_dilate (h : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) {r : ℝ} (hr : 0 < r) :
    ∃ u : H10 (h.smul₀ hr.ne'), H10.toL2 (h.smul₀ hr.ne') u ≠ 0 ∧
      DirichletSpectrum.WeakMode (h.smul₀ hr.ne') (principal Ω/r^2) u := by
  rw [← principal_dilate h hne hr]
  exact (planar_principal_weakMode (h.smul₀ hr.ne') (hb.smul₀ r) (hne.image (fun x => r • x))).2

end PDELib.Elliptic.DirichletDilation
