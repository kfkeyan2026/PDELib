module

public import PDELib.FunctionSpaces.Sobolev.CompleteLp
public import Mathlib.Data.Fin.Tuple.Take

/-! All finite orders W^{k,p} on Euclidean open sets, including p=1 and p=∞.
Coordinates are Lp classes indexed by ordered derivative words of length ≤ k.
Successive weak derivatives are imposed by closed integration-by-parts kernels. -/
@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace PDELib.FunctionSpaces.Sobolev.HigherOrder
open PDELib.FunctionSpaces.WeakDerivative
variable {d k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
abbrev Word (d k : ℕ) := (n : Fin (k+1)) × (Fin n.val → Fin d)
abbrev Ambient (k : ℕ) (p : ℝ≥0∞) (Ω : Set E) := Word d k → DomainLp p Ω

def word {n : ℕ} (hn : n ≤ k) (w : Fin n → Fin d) : Word d k := ⟨⟨n,by omega⟩,w⟩

def constraint (p : ℝ≥0∞) [Fact (1 ≤ p)] (Ω : Set E) {n : ℕ} (hn : n < k)
    (w : Fin n → Fin d) (i : Fin d) (φ : H1Test Ω) : Ambient k p Ω →L[ℝ] ℝ :=
  (lpTestPairing p (φ.partial_memLp_exponent i (conjugateExponent p))).comp
      (ContinuousLinearMap.proj (word hn.le w)) +
    (lpTestPairing p (φ.memLp_exponent (conjugateExponent p))).comp
      (ContinuousLinearMap.proj (word hn (Fin.snoc w i)))

def graph (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (Ω : Set E) : Submodule ℝ (Ambient k p Ω) :=
  ⨅ (n : ℕ) (hn : n < k) (w : Fin n → Fin d) (i : Fin d) (φ : H1Test Ω),
    (constraint p Ω hn w i φ).ker

theorem mem_graph_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set E} (u : Ambient k p Ω) :
    u ∈ graph k p Ω ↔ ∀ (n : ℕ) (hn : n < k) (w : Fin n → Fin d) (i : Fin d),
      WeakPartialIdentity i (u (word hn (Fin.snoc w i))) (u (word hn.le w)) Ω := by
  simp only [graph, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  have eval (n) (hn : n<k) (w : Fin n → Fin d) (i : Fin d) (φ : H1Test Ω) :
      constraint p Ω hn w i φ u =
        (∫ x in Ω, u (word hn.le w) x * fderiv ℝ φ.toFun x (EuclideanSpace.single i 1)) +
        ∫ x in Ω, u (word hn (Fin.snoc w i)) x * φ.toFun x := by
    simp only [constraint, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      lpTestPairing_apply]
  constructor
  · intro h n hn w i φ hs hc hsub
    have hx := h n hn w i ⟨φ,hs,hc,hsub⟩
    rw [eval] at hx
    exact eq_neg_of_add_eq_zero_left hx
  · intro h n hn w i φ
    rw [eval, h n hn w i φ.toFun φ.smooth φ.compact φ.support_subset, neg_add_cancel]

theorem graph_closed (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (Ω : Set E) :
    IsClosed (graph k p Ω : Set (Ambient k p Ω)) := by
  simp only [graph, Submodule.coe_iInf]
  exact isClosed_iInter fun n => isClosed_iInter fun hn => isClosed_iInter fun w =>
    isClosed_iInter fun i => isClosed_iInter fun φ => (constraint p Ω hn w i φ).isClosed_ker

abbrev Wkp (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (Ω : Set E) := ↥(graph k p Ω)

instance (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (Ω : Set E) : CompleteSpace (Wkp k p Ω) :=
  (graph_closed k p Ω).isComplete.completeSpace_coe

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set (EuclideanSpace ℝ (Fin d))}

def component (w : Word d k) : Wkp k p Ω →L[ℝ] DomainLp p Ω :=
  (ContinuousLinearMap.proj w).comp (graph k p Ω).subtypeL

theorem component_norm_le (w : Word d k) (u : Wkp k p Ω) : ‖component w u‖ ≤ ‖u‖ :=
  norm_le_pi_norm u.val w

def value : Wkp k p Ω →L[ℝ] DomainLp p Ω := component (word (Nat.zero_le k) Fin.elim0)

/-- On an open set the zeroth-order class determines every derivative class. -/
theorem value_injective (hΩ : IsOpen Ω) : Function.Injective (value (k := k) (p := p) (Ω := Ω)) := by
  intro u v hbase
  have aux (n : ℕ) (hn : n ≤ k) (w : Fin n → Fin d) : u.val (word hn w) = v.val (word hn w) := by
    induction n with
    | zero =>
      have hw : w = Fin.elim0 := Subsingleton.elim _ _
      subst w
      exact hbase
    | succ n ih =>
      have ht : n < k := hn
      let a := Fin.init w
      let i := w (Fin.last n)
      have hw : Fin.snoc a i = w := Fin.snoc_init_self w
      have hu := (mem_graph_iff u.val).mp u.property n ht a i
      have hv := (mem_graph_iff v.val).mp v.property n ht a i
      rw [← ih ht.le a] at hv
      rw [hw] at hu hv
      apply Lp.ext
      exact hu.ae_eq hΩ hv ((Lp.memLp _).locallyIntegrable (Fact.out : 1 ≤ p))
        ((Lp.memLp _).locallyIntegrable (Fact.out : 1 ≤ p))
  apply Subtype.ext
  funext w
  exact aux w.1.val (by omega) w.2

/-- The first derivative layer agrees with the original public graph space. -/
def toFirst (hk : 0 < k) (u : Wkp k p Ω) : W1p p Ω :=
  ⟨(value u, fun i => u.val (word hk (Fin.snoc Fin.elim0 i))), by
    apply (mem_w1pGraph_iff _).mpr
    exact (mem_graph_iff _).mp u.property 0 hk Fin.elim0⟩

def firstJet (u : W1p p Ω) (w : Word d 1) : DomainLp p Ω :=
  match w with
  | ⟨⟨0,_⟩,_⟩ => W1p.toLp u
  | ⟨⟨n+1,_⟩,v⟩ => W1p.partialLp (v (Fin.last n)) u

def ofFirst (u : W1p p Ω) : Wkp 1 p Ω := ⟨firstJet u, by
  apply (mem_graph_iff _).mpr
  intro n hn w i
  have hz : n = 0 := by omega
  subst n
  change WeakPartialIdentity i (W1p.partialLp (Fin.snoc (α := fun _ => Fin d) w i (Fin.last 0)) u) (W1p.toLp u) Ω
  rw [Fin.snoc_last]
  exact u.weakPartialIdentity i⟩

/-- Equivalence of the all-orders construction at k=1 with the v0.5 API. -/
def firstEquiv (hΩ : IsOpen Ω) : Wkp 1 p Ω ≃ W1p p Ω where
  toFun := toFirst Nat.zero_lt_one
  invFun := ofFirst
  left_inv _ := value_injective hΩ rfl
  right_inv _ := W1p.toLp_injective hΩ rfl

end PDELib.FunctionSpaces.Sobolev.HigherOrder
