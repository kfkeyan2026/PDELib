import PDELibNextR24.Bubble.GeneralDomainPoisson

/-!
# Actual linearity of the full-domain classical Poisson construction

Original private PDELib R25 proofs by OpenAI Codex /poisson_algebra_r25.
Linearity is proved from the actual R24 logarithmic-potential/Perron solution
and its classical uniqueness theorem. No inverse, linearity, or weak-solution
uniqueness is supplied as a hypothesis. The inherited PDELib, Mathlib and
qinz1yang/differential-geometry source credits remain in force. Personal
research use only; preserve all dependency notices and author acknowledgments.
-/
noncomputable section
open Set Metric InnerProductSpace
namespace PDELibNextR25.GeneralDomainPoissonAlgebra
open PDELibNextR7.MovingProjection
open PDELibNextR24.GeneralDomainPoisson

/-- The actual source-and-boundary solver is additive on the original closure. -/
theorem solution_add (D : Domain) {f q g h : ℂ → ℝ}
    (hfc : HasCompactSupport f) (hf : ContDiff ℝ 2 f)
    (hqc : HasCompactSupport q) (hq : ContDiff ℝ 2 q)
    (hg : ContinuousOn g (frontier D.region))
    (hh : ContinuousOn h (frontier D.region)) :
    EqOn (solution D (f+q) (g+h)) (solution D f g+solution D q h)
      (closure D.region) := by
  have F := solve D hfc hf hg
  have Q := solve D hqc hq hh
  have S := solve D (hfc.add hqc) (hf.add hq) (hg.add hh)
  apply EqOn.symm
  apply S.2.2.2 _ (F.1.add Q.1)
  · intro z hz
    refine ⟨(F.2.1 z hz).1.add (Q.2.1 z hz).1,?_⟩
    rw [(F.2.1 z hz).1.laplacian_add (Q.2.1 z hz).1,
      (F.2.1 z hz).2,(Q.2.1 z hz).2]
    simp only [Pi.add_apply]
    ring
  · intro z hz
    change solution D f g z+solution D q h z=g z+h z
    rw [F.2.2.1 hz,Q.2.2.1 hz]

/-- Constant real multiplication preserves the true compact ambient source. -/
theorem compact_smul {f : ℂ → ℝ} (hc : HasCompactSupport f) (c : ℝ) :
    HasCompactSupport (c • f) := hc.smul_left (f := fun _ => c)

/-- Actual source and boundary scaling, with no assumed linear inverse. -/
theorem solution_smul (D : Domain) {f g : ℂ → ℝ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ 2 f)
    (hg : ContinuousOn g (frontier D.region)) (c : ℝ) :
    EqOn (solution D (c • f) (c • g)) (c • solution D f g)
      (closure D.region) := by
  have F := solve D hc hf hg
  have S := solve D (compact_smul hc c) (hf.const_smul c) (hg.const_smul c)
  apply EqOn.symm
  apply S.2.2.2 _ (F.1.const_smul c)
  · intro z hz
    refine ⟨(F.2.1 z hz).1.const_smul c,?_⟩
    rw [laplacian_smul c (F.2.1 z hz).1,(F.2.1 z hz).2]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  · intro z hz
    change c*solution D f g z=c*g z
    rw [F.2.2.1 hz]

/-- The actual zero source with zero boundary gives the zero classical field. -/
theorem solution_zero (D : Domain) :
    EqOn (solution D (fun _=>0) (fun _=>0)) (fun _=>0) (closure D.region) := by
  have S := solve D (f:=fun _=>0) (g:=fun _=>0)
    (by simp [HasCompactSupport]) contDiff_const continuousOn_const
  apply EqOn.symm
  apply S.2.2.2 _ continuousOn_const
  · intro z _
    exact ⟨contDiffAt_const,by simp only [laplacian_const,Pi.zero_apply,neg_zero]⟩
  · exact fun _ _ => rfl

end PDELibNextR25.GeneralDomainPoissonAlgebra
