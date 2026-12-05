module
public import PDELibNextR4.Elliptic.PerronReplacement
public import PDELibNextR4.Elliptic.PerronCountable

/-! # A single monotone sequence of continuous Perron lower functions
Second countability of the closed domain selects a countable cofinal family.
Finite maxima then increase to the entire continuous-class envelope at every
point simultaneously, while the boundary comparison controls their size. -/
@[expose] public noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology
namespace PDELib.Elliptic.DomainPerron
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def continuousValues (Ω : Set E) (g : E → ℝ) (x : E) : Set ℝ :=
  {a | ∃ u : E → ℝ, ContinuousCompetitor Ω g u ∧ u x = a}

def continuousEnvelope (Ω : Set E) (g : E → ℝ) (x : E) : ℝ := sSup (continuousValues Ω g x)

section
variable [Nontrivial E]

theorem continuous_constant {Ω : Set E} {g : E → ℝ} {a : ℝ} (h : ∀ z ∈ frontier Ω, a ≤ g z) :
    ContinuousCompetitor Ω g (fun _ => a) :=
  ⟨continuousOn_const,(competitor_of_harmonic harmonicContOnCl_const (eqOn_refl _ _)).compare,h⟩

end

theorem continuous_upper {Ω : Set E} (ho : IsOpen Ω) (hc : IsCompact (closure Ω)) {g u : E → ℝ}
    (hu : ContinuousCompetitor Ω g u) {C : ℝ} (hC : ∀ x ∈ frontier Ω, g x ≤ C) :
    ∀ x ∈ closure Ω, u x ≤ C :=
  HarmonicComparison.le_harmonic ho hc hu.continuous.upperSemicontinuousOn hu.compare harmonicContOnCl_const
    (fun x hx => (hu.trace x hx).trans (hC x hx))

theorem continuousValues_bounded {Ω : Set E} (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    {g : E → ℝ} {C : ℝ} (hC : ∀ x ∈ frontier Ω, g x ≤ C) {x : E} (hx : x ∈ closure Ω) :
    C ∈ upperBounds (continuousValues Ω g x) := by
  rintro _ ⟨u,hu,rfl⟩
  exact continuous_upper ho hc hu hC x hx

theorem continuous_le_envelope {Ω : Set E} (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    {g u : E → ℝ} {C : ℝ} (hC : ∀ x ∈ frontier Ω, g x ≤ C) (hu : ContinuousCompetitor Ω g u)
    {x : E} (hx : x ∈ closure Ω) : u x ≤ continuousEnvelope Ω g x :=
  le_csSup ⟨C,continuousValues_bounded ho hc hC hx⟩ ⟨u,hu,rfl⟩

variable [Nontrivial E]

theorem exists_continuous_maximizing_sequence {Ω : Set E} (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    {g : E → ℝ} {M : ℝ} (hM : ∀ x ∈ frontier Ω, |g x| ≤ M) :
    ∃ u : ℕ → E → ℝ, (∀ n, ContinuousCompetitor Ω g (u n)) ∧
      (∀ n x, -M ≤ u n x) ∧ (∀ x, Monotone (fun n => u n x)) ∧
      ∀ x ∈ closure Ω, Tendsto (fun n => u n x) atTop (𝓝 (continuousEnvelope Ω g x)) := by
  classical
  let A := {v : E → ℝ // ContinuousCompetitor Ω g v}
  have hlow : ContinuousCompetitor Ω g (fun _ => -M) :=
    continuous_constant (fun x hx => (abs_le.mp (hM x hx)).1)
  have : Nonempty A := ⟨⟨_,hlow⟩⟩
  obtain ⟨k,hk⟩ := countable_lower_family (X := closure Ω) (ι := A)
    (fun i x => i.val x) (fun i => i.property.continuous.domRestrict)
  let u : ℕ → E → ℝ := Nat.rec (fun _ => -M) (fun n v x => max (v x) ((k n).val x))
  have hu (n : ℕ) : ContinuousCompetitor Ω g (u n) := by
    induction n with
    | zero => exact hlow
    | succ n h => exact h.max (k n).property
  have hmono (x : E) : Monotone (fun n => u n x) :=
    monotone_nat_of_le_succ (fun n => le_max_left (u n x) ((k n).val x))
  refine ⟨u,hu,fun n x => hmono x (Nat.zero_le n),hmono,?_⟩
  intro x hx
  have hb := continuousValues_bounded ho hc (fun z hz => (abs_le.mp (hM z hz)).2) hx
  have hn : (continuousValues Ω g x).Nonempty := ⟨-M,fun _ => -M,hlow,rfl⟩
  apply tendsto_order.mpr
  constructor
  · intro t ht
    obtain ⟨_,⟨v,hv,rfl⟩,hlt⟩ := (lt_csSup_iff ⟨M,hb⟩ hn).mp ht
    obtain ⟨j,hj⟩ := hk ⟨x,hx⟩ t ⟨v,hv⟩ hlt
    filter_upwards [eventually_ge_atTop (j+1)] with n h
    exact (hj.trans_le (le_max_right (u j x) ((k j).val x))).trans_le (hmono x h)
  · intro t ht
    exact Filter.Eventually.of_forall fun n =>
      (le_csSup ⟨M,hb⟩ (show u n x ∈ continuousValues Ω g x from ⟨u n,hu n,rfl⟩)).trans_lt ht

end PDELib.Elliptic.DomainPerron
