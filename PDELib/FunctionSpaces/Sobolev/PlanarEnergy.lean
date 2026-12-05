module

public import PDELib.FunctionSpaces.Sobolev.PlanarEmbedding
public import PDELib.FunctionSpaces.Sobolev.DirichletGradient

/-! # Planar gradient energy
在有界平面开集上，由 W¹,¹₀ 到 L² 的临界估计取得 Poincaré 不等式，并用
实际弱梯度给出零迹空间的 Hilbert 实现。 -/
@[expose] public noncomputable section
open Set MeasureTheory Filter
open scoped NNReal ENNReal Topology InnerProductSpace
namespace PDELib.FunctionSpaces.Sobolev.DirichletGradient
variable {Ω : Set (EuclideanSpace ℝ (Fin 2))}
set_option maxHeartbeats 1200000

/-- Planar Poincaré bound for the zero-trace graph norm. -/
theorem planar_graph_bound (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    ∃ C : ℝ≥0, ∀ u : H10 hΩ, ‖u‖ ≤ C * ‖gradient hΩ u‖ := by
  let μ := volume.restrict Ω
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let V := μ univ ^ (1/(1:ℝ) - 1/2)
  have hV : V ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ)
  let S := ENNReal.ofReal (Embedding.CGns 2 1)
  let K := S * 2 * V
  have hK : K ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)) hV
  refine ⟨max 1 K.toNNReal, fun u => ?_⟩
  let v := H10.toL2 hΩ u
  let w₂ := H1.toWitness (H10.toH1 hΩ u)
  let w : W1pWitness (ENNReal.ofReal 1) v Ω := {
    one_le := by norm_num
    memLp := w₂.memLp.mono_exponent (by norm_num)
    weakGrad := w₂.weakGrad
    weakGrad_component_memLp := fun i => (w₂.weakGrad_component_memLp i).mono_exponent (by norm_num)
    isWeakGrad := w₂.isWeakGrad }
  have hv : MemW01p (ENNReal.ofReal 1) v Ω := (u.memH01 hΩ).lowerExponent
    (by norm_num) (by norm_num) (by norm_num)
  have hc := hv.critical_estimate hΩ (by norm_num) (by norm_num) w
  have hcrit : eLpNorm v 2 μ ≤ S * eLpNorm (fun x => ‖w₂.weakGrad x‖) 1 μ := by
    norm_num [w, μ, S] at hc ⊢
    exact hc
  have hcomp : eLpNorm (fun x => ‖w₂.weakGrad x‖) 1 μ ≤
      eLpNorm (fun x => ‖w₂.weakGrad x‖) 2 μ * V := by
    simpa only [V, ENNReal.toReal_one, ENNReal.toReal_ofNat] using
      (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := fun x => ‖w₂.weakGrad x‖)
        (μ := μ) (show (1:ℝ≥0∞) ≤ 2 by norm_num) zero_lt_one)
  have h2 : eLpNorm v 2 μ ≤ K * ENNReal.ofReal ‖gradient hΩ u‖ := by
    calc
      _ ≤ S * (eLpNorm (fun x => ‖w₂.weakGrad x‖) 2 μ * V) :=
        hcrit.trans (mul_le_mul_right hcomp S)
      _ ≤ S * (ENNReal.ofReal ((2:ℝ)*‖gradient hΩ u‖) * V) :=
        mul_le_mul_right (mul_le_mul_left (by simpa using grad_estimate hΩ u) V) S
      _ = _ := by simp only [K, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]; ac_rfl
  change max ‖v‖ ‖u.val.val.2‖ ≤ _
  apply max_le
  · rw [← Lp.eNorm_def, ← ofReal_norm] at h2
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top) h2
    simp only [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul] at hreal
    exact hreal.trans (mul_le_mul_of_nonneg_right
      (show K.toReal ≤ ↑(max 1 K.toNNReal) by exact_mod_cast le_max_right 1 K.toNNReal)
      (norm_nonneg _))
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    exact (PiLp.norm_apply_le (gradient hΩ u) i).trans (le_mul_of_one_le_left
      (norm_nonneg _) (by exact_mod_cast le_max_left (1:ℝ≥0) K.toNNReal))

/-- The pure gradient energy norm and the original graph norm give the same space. -/
def planarEquiv (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    H10 hΩ ≃L[ℝ] Energy hΩ :=
  @rangeEquiv (H10 hΩ) (PiLp 2 (fun _ : Fin 2 => DomainL2 Ω)) inferInstance inferInstance
    (H10.completeSpace hΩ) inferInstance inferInstance (gradient hΩ) inferInstance (planar_graph_bound hΩ hb)

theorem planarComplete (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    CompleteSpace (Energy hΩ) :=
  @completeRange (H10 hΩ) (PiLp 2 (fun _ : Fin 2 => DomainL2 Ω)) inferInstance inferInstance
    (H10.completeSpace hΩ) inferInstance inferInstance (gradient hΩ) inferInstance (planar_graph_bound hΩ hb)

theorem planar_form (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u v : H10 hΩ) :
    inner ℝ (planarEquiv hΩ hb u) (planarEquiv hΩ hb v) =
      ∑ i : Fin 2, ∫ x in Ω, H1.partialL2 i u.val x * H1.partialL2 i v.val x := by
  change inner ℝ (gradient hΩ u) (gradient hΩ v) = _
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall (fun x => by
    change (H1.partialL2 i v.val x) * (H1.partialL2 i u.val x) = _
    exact mul_comm _ _))

end PDELib.FunctionSpaces.Sobolev.DirichletGradient
