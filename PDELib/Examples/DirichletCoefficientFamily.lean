module

public import PDELib.Elliptic.DirichletSpectrum
public import Mathlib.Analysis.Analytic.Constructions

/-! # Principal weak eigenvalue under constant coefficient perturbations
在任意非空有界欧氏开集及维数至少三时，若主部系数为正常数 a、势为常数 q，
则最低 Dirichlet 弱特征值关于 (a,q) 联合实解析，同一首模态适用于全部参数。 -/
@[expose] public noncomputable section
open Set MeasureTheory InnerProductSpace
open PDELib.FunctionSpaces.Sobolev PDELib.Elliptic.DirichletSpectrum
namespace PDELib.Examples.DirichletCoefficientFamily
variable {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
set_option maxHeartbeats 1200000

/-- Weak equation for −aΔ+q with constant coefficients. -/
def Mode (h : IsOpen Ω) (a q lam : ℝ) (u : H10 h) : Prop :=
  ∀ v : H10 h, a * (∑ i : Fin d, ∫ x in Ω, H1.partialL2 i u.val x * H1.partialL2 i v.val x) +
    q * (∫ x in Ω, H10.toL2 h u x * H10.toL2 h v x) =
    lam * ∫ x in Ω, H10.toL2 h u x * H10.toL2 h v x

omit [NeZero d] in
private theorem mass (h : IsOpen Ω) (v : H10 h) :
    (∫ x in Ω, H10.toL2 h v x * H10.toL2 h v x) = ‖H10.toL2 h v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  rfl

/-- The least weak eigenvalue for every a>0 and q∈ℝ. Its eigenfunction is
independent of both parameters, and its variation is jointly real analytic. -/
theorem exists_analytic_principal (h : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hd : 2 < (d : ℝ)) (hne : Ω.Nonempty) :
    ∃ (l : ℝ) (u : H10 h), 0 < l ∧ H10.toL2 h u ≠ 0 ∧
      (∀ a : ℝ, 0 < a → ∀ q : ℝ, Mode h a q (a*l+q) u ∧
        IsLeast {s : ℝ | ∃ v : H10 h, H10.toL2 h v ≠ 0 ∧ Mode h a q s v} (a*l+q)) ∧
      ∀ z : ℝ × ℝ, AnalyticAt ℝ (fun t : ℝ × ℝ => t.1*l+t.2) z := by
  obtain ⟨l,hl,b,u,hu,hm⟩ := first_eigenvalue h hb hd hne
  refine ⟨l,u,hl,hu,?_,fun z => (analyticAt_fst.mul analyticAt_const).add analyticAt_snd⟩
  intro a ha q
  have hmode : Mode h a q (a*l+q) u := by
    intro v
    rw [hm v]
    ring
  refine ⟨hmode,⟨u,hu,hmode⟩,?_⟩
  rintro s ⟨v,hv,heq⟩
  have hx := heq v
  rw [← DirichletGradient.dirichlet_form h hb hd, real_inner_self_eq_norm_sq, mass] at hx
  have hbnd := mul_le_mul_of_nonneg_left (b v) ha.le
  have hn : 0 < ‖H10.toL2 h v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  apply (le_of_mul_le_mul_right _ hn)
  nlinarith
end PDELib.Examples.DirichletCoefficientFamily
