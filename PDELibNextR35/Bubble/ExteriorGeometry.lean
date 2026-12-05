import PDELibNextR34.Bubble.WeakRescaling

/-!
# The actual punctured exterior domain and its boundary

Original private PDELib R35 proofs by OpenAI Codex /root, 2026.
The exterior boundary is derived from the original physical domain and the
inner circle; it is not a separately supplied geometric decomposition.
Inherited PDELib and Mathlib authorship and notices are retained.
Personal research use only; no publication or external transmission.
-/
noncomputable section
open Set Metric
namespace PDELibNextR35.ExteriorGeometry

def exterior (Ω : Set ℂ) (R : ℝ) (ξ : ℂ) : Set ℂ :=
  Ω ∩ {x | R < ‖x-ξ‖}

theorem isOpen_exterior {Ω : Set ℂ} (ho : IsOpen Ω) (R : ℝ) (ξ : ℂ) :
    IsOpen (exterior Ω R ξ) :=
  ho.inter (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)

theorem closure_subset (Ω : Set ℂ) (R : ℝ) (ξ : ℂ) :
    closure (exterior Ω R ξ) ⊆ closure Ω ∩ {x | R ≤ ‖x-ξ‖} := by
  apply closure_minimal
  · intro x hx
    change x∈Ω ∧ R<‖x-ξ‖ at hx
    exact ⟨subset_closure hx.1,show R≤‖x-ξ‖ from hx.2.le⟩
  · exact isClosed_closure.inter
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)

theorem compact_closure {Ω : Set ℂ} (hc : IsCompact (closure Ω)) (R : ℝ) (ξ : ℂ) :
    IsCompact (closure (exterior Ω R ξ)) :=
  hc.of_isClosed_subset isClosed_closure (fun _ hx => (closure_subset Ω R ξ hx).1)

theorem frontier_cases (Ω : Set ℂ) (R : ℝ) (ξ : ℂ) {x : ℂ}
    (hx : x ∈ frontier (exterior Ω R ξ)) :
    x ∈ frontier Ω ∨ ‖x-ξ‖=R := by
  have H := frontier_inter_subset Ω {x | R<‖x-ξ‖} hx
  rcases H with H | H
  · exact Or.inl H.1
  · exact Or.inr ((frontier_lt_subset_eq continuous_const
      (continuous_id.sub continuous_const).norm H.2).symm)

end PDELibNextR35.ExteriorGeometry
