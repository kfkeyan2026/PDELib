module

public import PDELib.FunctionSpaces.Sobolev.DirichletMarkov
public import PDELib.Elliptic.DirichletSpectrum

/-! A nonnegative first weak Dirichlet eigenfunction on any nonempty bounded
open subset of Euclidean space of dimension at least three. The domain need
not be connected. Nonnegativity is measured in the physical L² space. 
在任意非空高维有界开集上选择非负的第一 Dirichlet 特征函数。
-/
@[expose] public noncomputable section
open Set MeasureTheory Filter InnerProductSpace
open scoped ENNReal Topology
open PDELib.FunctionSpaces.Sobolev PDELib.Operators.CompactEnergySpectrum
namespace PDELib.Elliptic.DirichletSpectrum
set_option maxHeartbeats 1600000

/-- First variation of a sharp Rayleigh bound. -/
private theorem mode_of_sharp_bound {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] (j : H →L[ℝ] L)
    {c : ℝ} (hb : ∀ w, c * ‖j w‖^2 ≤ ‖w‖^2) {w : H} (hw : c * ‖j w‖^2 = ‖w‖^2) :
    Mode j c w := by
  intro v
  let f (t : ℝ) := c*‖j w + t • j v‖^2 - ‖w + t • v‖^2
  have hm : IsLocalMax f 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change f t ≤ f 0
    simp only [f, zero_smul,add_zero,hw,sub_self,sub_nonpos]
    simpa only [map_add,map_smul] using hb (w+t•v)
  have hH : HasDerivAt (fun t : ℝ => w + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add w
  have hL : HasDerivAt (fun t : ℝ => j w + t • j v) (j v) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (j v)).const_add (j w)
  have hd : HasDerivAt f
      (c*(2 * inner ℝ (j w + (0:ℝ) • j v) (j v)) - 2 * inner ℝ (w + (0:ℝ) • v) v) 0 := by
    simpa only [f, Pi.sub_def] using (hL.norm_sq.const_mul c).sub hH.norm_sq
  have hz := hm.hasDerivAt_eq_zero hd
  simp only [zero_smul,add_zero] at hz
  linarith

/-- The sharp Dirichlet Rayleigh bound is attained by a nonnegative nonzero
weak mode, using all H¹₀ tests and no boundary regularity assumption. -/
theorem first_nonnegative_mode {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 < (d : ℝ)) (hne : Ω.Nonempty) :
    ∃ c : ℝ, 0 < c ∧ (∀ v : H10 h, c*‖H10.toL2 h v‖^2 ≤ ‖DirichletGradient.equiv h hb hd v‖^2) ∧
      ∃ u : H10 h, 0 ≤ H10.toL2 h u ∧ H10.toL2 h u ≠ 0 ∧ WeakMode h c u := by
  let : CompleteSpace (DirichletGradient.Energy h) := DirichletGradient.complete h hb hd
  let e := DirichletGradient.equiv h hb hd
  let j := value h hb hd
  have hn : j ≠ 0 := by
    obtain ⟨u,hu⟩ := H10.exists_toL2_ne_zero h hne
    intro hz
    have z : j (e u) = 0 := by rw [hz]; rfl
    exact hu (by simpa [j,value,e] using z)
  obtain ⟨hc,hbound,w,hw,_,hm⟩ := rayleigh_minimum j (value_compact h hb hd) hn
  let c := (‖j‖^2)⁻¹
  obtain ⟨u,hu,hg⟩ := DirichletMarkov.exists_abs h hb hd (e.symm w)
  have hu' : j (e u) = |j w| := by simpa [j,value,e] using hu
  have hsize : ‖j (e u)‖ = ‖j w‖ := by rw [hu',norm_abs_eq_norm]
  have he : ‖e u‖ ≤ ‖w‖ := by
    change ‖e u‖ ≤ ‖e (e.symm w)‖ at hg
    simpa using hg
  have hsharp : c * ‖j (e u)‖^2 = ‖e u‖^2 := by
    apply le_antisymm (hbound _)
    have h := hm w
    simp only [real_inner_self_eq_norm_sq] at h
    rw [hsize, ← h]
    exact pow_le_pow_left₀ (norm_nonneg _) he 2
  have hmode := weakMode_of_mode h hb hd (mode_of_sharp_bound j hbound hsharp)
  refine ⟨c,hc,fun v => ?_,u,?_,?_,?_⟩
  · simpa [c,j,value,e] using hbound (e v)
  · rw [hu]; exact abs_nonneg _
  · intro hz
    have hez : j (e u) = 0 := by simpa [j,value,e] using hz
    have hzw : j w = 0 := norm_eq_zero.mp (by rw [← hsize,hez,norm_zero])
    have eq : w = 0 := value_injective h hb hd (show j w = j 0 by rw [hzw,map_zero])
    simp [eq] at hw
  · simpa [e] using hmode

end PDELib.Elliptic.DirichletSpectrum
