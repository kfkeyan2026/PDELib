import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Closed range of a real compact perturbation of the identity

Original PDELib R27 private-research proofs by OpenAI Codex /resonant_closed_r27.
The compactness contradiction follows the standard Fredholm argument. We reuse
Mathlib's compact-operator subsequence API (Bhavik Mehta), complemented subspaces
(Yury Kudryashov and Sharvil Kesarwani), and the finite-dimensional Hahn--Banach
complement theorem. These dependencies retain their Apache-2.0 notices.
No spectral nonresonance, closed range, or inverse estimate is an input.
The constants below concern one fixed operator, not a concentrating family.
-/
noncomputable section
open Set Filter Topology
namespace PDELibNextR27.CompactClosedRange

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- On a closed subspace disjoint from its kernel, `I-K` is bounded below.
The estimate is proved by compactness, rather than supplied as a hypothesis. -/
theorem bounded_below (K : X →L[ℝ] X) (hK : IsCompactOperator K)
    (P : Submodule ℝ X) (hP : IsClosed (P : Set X))
    (hker : ∀ x ∈ P, (1-K) x=0 → x=0) :
    ∃ c : ℝ, 0<c ∧ ∀ x : P, c*‖x‖ ≤ ‖(1-K) (x : X)‖ := by
  by_contra! h
  have hn (ε : ℝ) (hε : 0<ε) :
      ∃ x : P, ‖x‖=1 ∧ ‖(1-K) (x : X)‖<ε := by
    obtain ⟨x,hx⟩ := h ε hε
    have hx0 : ‖x‖≠0 := by
      intro hz
      have xz : x=0 := norm_eq_zero.mp hz
      simp [xz] at hx
    refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
      exact inv_mul_cancel₀ hx0
    · change ‖(1-K) (‖x‖⁻¹ • (x : X))‖<ε
      rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
      exact (inv_mul_lt_iff₀ (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0))).2
        (by simpa [mul_comm] using hx)
  obtain ⟨φ, -, hφpos, hφ⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose x hxnorm hxsmall using fun n => hn (φ n) (hφpos n)
  have hxzero : Tendsto (fun n => (1-K) (x n : X)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hxsmall n).le) hφ
  obtain ⟨C,hC,hCsub⟩ := hK.image_closedBall_subset_compact 1
  obtain ⟨y, -, ψ, hψ, hψlim⟩ := hC.tendsto_subseq
    (x := fun n => K (x n : X)) (fun n => hCsub ⟨x n, by simpa using (hxnorm n).le, rfl⟩)
  have hxlim : Tendsto (fun n => (x (ψ n) : X)) atTop (𝓝 y) := by
    have H := (hxzero.comp hψ.tendsto_atTop).add hψlim
    simpa using H
  have hyP : y∈P := hP.mem_of_tendsto hxlim (Eventually.of_forall (fun n => (x (ψ n)).property))
  have hyzero : (1-K) y=0 :=
    tendsto_nhds_unique ((1-K).continuous.continuousAt.tendsto.comp hxlim)
      (hxzero.comp hψ.tendsto_atTop)
  have hy : y=0 := hker y hyP hyzero
  have hynorm : ‖y‖=1 := tendsto_nhds_unique hxlim.norm
    (by simpa only [show (fun n => ‖(x (ψ n) : X)‖)=(fun _ : ℕ => (1 : ℝ)) from
      funext (fun n => hxnorm (ψ n))] using tendsto_const_nhds)
  simp [hy] at hynorm

/-- The same quantitative conclusion as an antilipschitz restriction. -/
theorem antilipschitz (K : X →L[ℝ] X) (hK : IsCompactOperator K)
    (P : Submodule ℝ X) (hP : IsClosed (P : Set X))
    (hker : ∀ x ∈ P, (1-K) x=0 → x=0) :
    ∃ c, AntilipschitzWith c ((1-K).comp P.subtypeL) := by
  rw [antilipschitzWith_iff_exists_mul_le_norm]
  exact bounded_below K hK P hP hker

/-- Every kernel of `I-K` is finite dimensional, including resonant operators. -/
theorem finiteDimensional_kernel (K : X →L[ℝ] X) (hK : IsCompactOperator K) :
    FiniteDimensional ℝ (1-K).ker := by
  let N := (1-K).ker
  have hfix (x : N) : K x=(x : X) := by
    have H : (1-K) x=0 := x.property
    exact (sub_eq_zero.mp H).symm
  have hmap (x : N) : K x∈N := by
    rw [hfix x]
    exact x.property
  have hc := (hK.comp_clm N.subtypeL).codRestrict hmap (1-K).isClosed_ker
  have he : Set.codRestrict (K ∘ N.subtypeL) N hmap=(id : N → N) := by
    funext x
    exact Subtype.ext (hfix x)
  rw [he] at hc
  exact FiniteDimensional.of_isCompactOperator_id hc

variable [CompleteSpace X]

/-- A compact perturbation of the identity has closed range even at resonance. -/
theorem isClosed_range (K : X →L[ℝ] X) (hK : IsCompactOperator K) :
    IsClosed (Set.range (1-K : X →L[ℝ] X)) := by
  let := finiteDimensional_kernel K hK
  obtain ⟨P,hP,hNP⟩ :=
    (Submodule.ClosedComplemented.of_finiteDimensional (1-K).ker).exists_isClosed_isCompl
  have hker (x : X) (hx : x∈P) (hAx : (1-K) x=0) : x=0 := by
    have hxN : x∈(1-K).ker := hAx
    have H : x∈(1-K).ker ⊓ P := ⟨hxN,hx⟩
    rw [hNP.disjoint.eq_bot] at H
    exact H
  obtain ⟨c,hc⟩ := antilipschitz K hK P hP hker
  let : CompleteSpace P := hP.completeSpace_coe
  have hr := (hc.isClosedEmbedding ((1-K).comp P.subtypeL).uniformContinuous).isClosed_range
  have he : Set.range ((1-K).comp P.subtypeL) = Set.range (1-K : X →L[ℝ] X) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨p,n,hp,hn,heq⟩ :=
        Submodule.codisjoint_iff_exists_add_eq.mp hNP.symm.codisjoint x
      refine ⟨⟨p,hp⟩,?_⟩
      change (1-K) p=(1-K) x
      rw [←heq,map_add,show (1-K) n=0 from hn,add_zero]
  rwa [he] at hr

end PDELibNextR27.CompactClosedRange
