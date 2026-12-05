module

public import PDELib.Operators.RayleighMinimum
public import PDELib.FunctionSpaces.Sobolev.DirichletGradient
public import PDELib.FunctionSpaces.Sobolev.NonzeroTest
public import PDELib.FunctionSpaces.Sobolev.CompactOperator

/-! # Dirichlet eigenmodes on bounded open sets
在三维及以上的任意有界开集，用实际弱梯度和函数值的 L² 配对构造
Dirichlet 特征模态，给出能量空间的完备分解和第一特征值的变分刻画。
-/
@[expose] public noncomputable section
open Set MeasureTheory Filter InnerProductSpace Module.End
open PDELib.FunctionSpaces.Sobolev PDELib.Operators.CompactEnergySpectrum
namespace PDELib.Elliptic.DirichletSpectrum
set_option maxHeartbeats 1600000
variable {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- Value embedding on the gradient model of the Dirichlet energy space. -/
def value (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 < (d : ℝ)) :=
  (H10.toL2 h).comp (DirichletGradient.equiv h hb hd).symm.toContinuousLinearMap

theorem value_compact (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 < (d : ℝ)) :
    IsCompactOperator (value h hb hd) := (H10.isCompactOperator_toL2 h hb).comp_clm _

omit [NeZero d] in
theorem value_injective (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 < (d : ℝ)) :
    Function.Injective (value h hb hd) := by
  intro x y he
  apply (DirichletGradient.equiv h hb hd).symm.injective
  apply Subtype.ext
  exact H1.toL2_injective h he

/-- Weak eigenvalue identity with all H¹₀ test functions. -/
def WeakMode (h : IsOpen Ω) (lam : ℝ) (u : H10 h) : Prop :=
  ∀ v : H10 h, (∑ i : Fin d, ∫ x in Ω, H1.partialL2 i u.val x * H1.partialL2 i v.val x) =
    lam * ∫ x in Ω, H10.toL2 h u x * H10.toL2 h v x

omit [NeZero d] in
theorem weakMode_of_mode (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 < (d : ℝ))
    {lam : ℝ} {u : DirichletGradient.Energy h} (hu : Mode (value h hb hd) lam u) :
    WeakMode h lam ((DirichletGradient.equiv h hb hd).symm u) := by
  intro v
  let e := DirichletGradient.equiv h hb hd
  rw [← DirichletGradient.dirichlet_form h hb hd, ContinuousLinearEquiv.apply_symm_apply]
  rw [hu, L2.inner_def]
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change (H10.toL2 h (e.symm (e v)) x) * (H10.toL2 h (e.symm u) x) = _
  rw [e.symm_apply_apply, mul_comm]

/-- The positive first eigenvalue on a nonempty bounded open set, with its
sharp Rayleigh bound in the gradient norm and a nonzero weak eigenfunction. -/
theorem first_eigenvalue (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 < (d : ℝ))
    (hne : Ω.Nonempty) :
    ∃ lam : ℝ, 0 < lam ∧ (∀ v : H10 h, lam * ‖H10.toL2 h v‖ ^ 2 ≤
        ‖DirichletGradient.equiv h hb hd v‖ ^ 2) ∧
      ∃ u : H10 h, H10.toL2 h u ≠ 0 ∧ WeakMode h lam u := by
  let : CompleteSpace (DirichletGradient.Energy h) := DirichletGradient.complete h hb hd
  let e := DirichletGradient.equiv h hb hd
  let j := value h hb hd
  have hn : j ≠ 0 := by
    obtain ⟨u,hu⟩ := H10.exists_toL2_ne_zero h hne
    intro hz
    have z : j (e u) = 0 := by rw [hz]; rfl
    exact hu (by simpa [j,value,e] using z)
  obtain ⟨hp,b,w,hw,_,hm⟩ := rayleigh_minimum j (value_compact h hb hd) hn
  refine ⟨_,hp,fun v => ?_,e.symm w,?_, weakMode_of_mode h hb hd hm⟩
  · simpa [j,value,e] using b (e v)
  · change j w ≠ 0
    intro hz
    have eq : w = 0 := value_injective h hb hd (show j w = j 0 by rw [hz,map_zero])
    simp [eq] at hw

/-- Finite-dimensional eigenspaces of the compact gradient inverse have dense
algebraic span; each nonzero vector gives an actual positive Dirichlet mode. -/
theorem modes_complete (h : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : 2 < (d : ℝ)) :
    let : CompleteSpace (DirichletGradient.Energy h) := DirichletGradient.complete h hb hd
    let T := (gram (value h hb hd)).toLinearMap
    (⨆ t : ℝ, eigenspace T t).topologicalClosure = ⊤ ∧
      (∀ t : ℝ, FiniteDimensional ℝ (eigenspace T t)) ∧
      ∀ t w, w ∈ eigenspace T t → w ≠ 0 → 0 < t ∧
        WeakMode h t⁻¹ ((DirichletGradient.equiv h hb hd).symm w) := by
  let : CompleteSpace (DirichletGradient.Energy h) := DirichletGradient.complete h hb hd
  obtain ⟨hc,hf,hm⟩ := spectral_resolution _ (value_compact h hb hd) (value_injective h hb hd)
  refine ⟨hc,hf,fun t w hw hn => ?_⟩
  obtain ⟨ht,hmode⟩ := hm t w hw hn
  exact ⟨ht, weakMode_of_mode h hb hd hmode⟩
end PDELib.Elliptic.DirichletSpectrum
