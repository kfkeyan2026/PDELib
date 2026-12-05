module

public import PDELib.FunctionSpaces.Sobolev.CriticalEmbedding
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Dirichlet energy on bounded open sets in dimension at least three
The weak-gradient range is a Hilbert space, continuously linearly equivalent to
the graph-norm definition of H¹₀. Its inner product is the actual Dirichlet form.
在任意维数至少为三的有界开集上用 Poincaré 不等式把已有图范数空间与 Dirichlet 能量空间联系。 -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace
set_option maxHeartbeats 1000000
namespace PDELib.FunctionSpaces.Sobolev.DirichletGradient

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- The distributional partial derivatives, with the Hilbert sum norm. -/
def gradient (hΩ : IsOpen Ω) : H10 hΩ →L[ℝ] PiLp 2 (fun _ : Fin d => DomainL2 Ω) :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => (H1.partialL2 i).comp (H10.toH1 hΩ)))

/-- The L² norm of the vector of weak derivatives is controlled by its Hilbert sum norm. -/
theorem grad_estimate (hΩ : IsOpen Ω) (u : H10 hΩ) :
    eLpNorm (fun x => ‖(H1.toWitness (H10.toH1 hΩ u)).weakGrad x‖) 2 (volume.restrict Ω) ≤
      ENNReal.ofReal ((d : ℝ) * ‖gradient hΩ u‖) := by
  let D := gradient hΩ u
  let w := H1.toWitness (H10.toH1 hΩ u)
  have hx (x : EuclideanSpace ℝ (Fin d)) : ‖w.weakGrad x‖ ≤ ∑ i, ‖D i x‖ := by
    have hsplit : w.weakGrad x = ∑ i, EuclideanSpace.single i (D i x) := by
      ext j
      simp [Finset.sum_apply, D, gradient, w, H1.toWitness]
    rw [hsplit]
    simpa using (norm_sum_le Finset.univ (fun i => EuclideanSpace.single i (D i x)))
  have hn (i : Fin d) : eLpNorm (fun x => ‖D i x‖) 2 (volume.restrict Ω) ≤ ENNReal.ofReal ‖D‖ := by
    rw [eLpNorm_norm (D i) (Lp.memLp (D i)).aestronglyMeasurable, ← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le D i)
  calc
    _ ≤ eLpNorm (∑ i : Fin d, (fun x => ‖D i x‖)) 2 (volume.restrict Ω) :=
      eLpNorm_mono_ae_real w.weakGrad_norm_memLp.aestronglyMeasurable
        (Eventually.of_forall (fun x => by simpa only [Finset.sum_apply, norm_norm] using hx x))
    _ ≤ ∑ i : Fin d, eLpNorm (fun x => ‖D i x‖) 2 (volume.restrict Ω) :=
      eLpNorm_sum_le (by norm_num)
    _ ≤ ∑ _i : Fin d, ENNReal.ofReal ‖D‖ := Finset.sum_le_sum (fun i _ => hn i)
    _ = _ := by simp [ENNReal.ofReal_mul, D]

/-- The complete graph norm is controlled by the Dirichlet seminorm. -/
theorem graph_bound (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 < (d : ℝ)) :
    ∃ C : ℝ≥0, ∀ u : H10 hΩ, ‖u‖ ≤ C * ‖gradient hΩ u‖ := by
  have : NeZero d := ⟨by intro hz; norm_num [hz] at hd⟩
  let μ := volume.restrict Ω
  let r : ℝ := (d : ℝ) * 2 / ((d : ℝ) - 2)
  have hrd : 2 ≤ r := by
    apply (le_div_iff₀ (sub_pos.mpr hd)).mpr
    linarith
  have hr : 0 < r := by linarith
  let V := μ univ ^ (1 / (2:ℝ) - 1 / r)
  have hV : V ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg
    (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hrd))
    (by simpa [μ] using (hb.measure_lt_top (μ := volume)).ne)
  let S := ENNReal.ofReal (Embedding.CGns d 2)
  let K := S * d * V
  have hK : K ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)) hV
  refine ⟨max 1 K.toNNReal, fun u => ?_⟩
  let v := H10.toL2 hΩ u
  have hcrit : eLpNorm v (ENNReal.ofReal r) μ ≤ S * ENNReal.ofReal ((d : ℝ) * ‖gradient hΩ u‖) := by
    have hm : MemW01p (ENNReal.ofReal 2) v Ω := by simpa [v] using u.memH01 hΩ
    let hw := hm.1.someWitness
    have hwEq := (H1.toWitness (H10.toH1 hΩ u)).weakGrad_ae_eq hw hΩ
    have h := hm.critical_estimate hΩ (by norm_num) hd hw
    have heq := eLpNorm_congr_ae (p := 2) (hwEq.fun_comp norm)
    simp only [Function.comp_def] at heq
    have h' : eLpNorm v (ENNReal.ofReal r) μ ≤ S * eLpNorm (fun x => ‖hw.weakGrad x‖) 2 μ := by
      simpa only [ENNReal.ofReal_ofNat] using h
    rw [← heq] at h'
    exact h'.trans (mul_le_mul_right (grad_estimate hΩ u) S)
  have h2 : eLpNorm v 2 μ ≤ K * ENNReal.ofReal ‖gradient hΩ u‖ := by
    calc
      _ ≤ eLpNorm v (ENNReal.ofReal r) μ * V := by
        have hq : (2 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
          simpa using ENNReal.ofReal_le_ofReal hrd
        simpa [V, μ, ENNReal.toReal_ofReal hr.le] using
          (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq (Lp.memLp v).aestronglyMeasurable)
      _ ≤ _ := (mul_le_mul_left hcrit V).trans_eq (by
        simp only [K, ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
        ac_rfl)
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

/-- Closed Hilbert subspace of gradients. -/
abbrev Energy (hΩ : IsOpen Ω) := (gradient hΩ).range

section ClosedEmbedding
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X →L[ℝ] Y)
theorem embedding_data (bound : ∃ C : ℝ≥0, ∀ x : X, ‖x‖ ≤ C * ‖f x‖) :
    Function.Injective f ∧ IsClosed (Set.range f) := by
  obtain ⟨C,h⟩ := bound
  have hf : AntilipschitzWith C f := f.antilipschitz_of_bound h
  exact ⟨hf.injective, hf.isClosed_range f.uniformContinuous⟩
variable [CompleteSpace Y]
noncomputable def rangeEquiv (bound : ∃ C : ℝ≥0, ∀ x : X, ‖x‖ ≤ C * ‖f x‖) :
    X ≃L[ℝ] f.range := f.equivRange (embedding_data f bound).1 (embedding_data f bound).2
theorem completeRange (bound : ∃ C : ℝ≥0, ∀ x : X, ‖x‖ ≤ C * ‖f x‖) :
    CompleteSpace f.range := (embedding_data f bound).2.isComplete.completeSpace_coe
end ClosedEmbedding


theorem closed_range (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 < (d : ℝ)) :
    IsClosed (Set.range (gradient hΩ)) :=
  (@embedding_data (H10 hΩ) (PiLp 2 (fun _ : Fin d => DomainL2 Ω)) inferInstance inferInstance
    (H10.completeSpace hΩ) inferInstance inferInstance (gradient hΩ) (graph_bound hΩ hb hd)).2

/-- The pure gradient energy norm and the original graph norm give the same space. -/
def equiv (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 < (d : ℝ)) :
    H10 hΩ ≃L[ℝ] Energy hΩ :=
  @rangeEquiv (H10 hΩ) (PiLp 2 (fun _ : Fin d => DomainL2 Ω)) inferInstance inferInstance
    (H10.completeSpace hΩ) inferInstance inferInstance (gradient hΩ) inferInstance (graph_bound hΩ hb hd)

theorem complete (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 < (d : ℝ)) :
    CompleteSpace (Energy hΩ) :=
  @completeRange (H10 hΩ) (PiLp 2 (fun _ : Fin d => DomainL2 Ω)) inferInstance inferInstance
    (H10.completeSpace hΩ) inferInstance inferInstance (gradient hΩ) inferInstance (graph_bound hΩ hb hd)

theorem dirichlet_form (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 < (d : ℝ)) (u v : H10 hΩ) :
    inner ℝ (equiv hΩ hb hd u) (equiv hΩ hb hd v) =
      ∑ i : Fin d, ∫ x in Ω, H1.partialL2 i u.val x * H1.partialL2 i v.val x := by
  change inner ℝ (gradient hΩ u) (gradient hΩ v) = _
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall (fun x => by
    change (H1.partialL2 i v.val x) * (H1.partialL2 i u.val x) = _
    exact mul_comm _ _))

end PDELib.FunctionSpaces.Sobolev.DirichletGradient
