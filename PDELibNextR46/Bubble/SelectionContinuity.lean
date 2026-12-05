import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed

/-!
# Continuity of a selected solution from a strict uniqueness margin

Original private PDELib R46 proofs by OpenAI Codex (contributor selection_cont_r46).
A selected solution is compared with a local continuous solution branch inside
an actual uniqueness radius. No continuity of the selected solution is assumed.
The comparison takes place on the explicit parameter subset; this does not
assert that the subset is open. The physical PDE hypotheses and uniqueness
radius must be supplied by the subsequent actual geometric application.
Credits: the imported Mathlib topology, order and real-continuity results,
including work by Johannes Hoelzl, Mario Carneiro and Yury Kudryashov, retain
their original Apache-2.0 notices. All inherited sources/authors are retained.
Personal research use only; no external publication or transmission.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace PDELibNextR46.SelectionContinuity

variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]

/-- A strict gap at the reference point places a continuous local branch
inside the same uniqueness radius as a possibly discontinuous selection.
Their equality is obtained on the original relative parameter neighbourhood. -/
theorem eventuallyEq_of_local_branch
    (V : Set P) (s ψ : P → X) (p₀ : P) (Rel : P → X → Prop)
    (g : X → ℝ) (r : P → ℝ)
    (hg : Continuous g) (hr : ContinuousWithinAt r V p₀)
    (hψ : ContinuousWithinAt ψ V p₀) (hsame : ψ p₀=s p₀)
    (hgap : g (s p₀)<r p₀)
    (hs : ∀ p∈V, Rel p (s p) ∧ g (s p)≤r p)
    (hψrel : ∀ᶠ p in 𝓝[V] p₀, Rel p (ψ p))
    (hunique : ∀ p∈V, ∀ x y : X,
      Rel p x → Rel p y → g x≤r p → g y≤r p → x=y) :
    s =ᶠ[𝓝[V] p₀] ψ := by
  have hcomp : ContinuousWithinAt (fun p => g (ψ p)) V p₀ :=
    hg.continuousAt.comp_continuousWithinAt hψ
  have hgap' : g (ψ p₀)<r p₀ := by rw [hsame]; exact hgap
  have hsmall : ∀ᶠ p in 𝓝[V] p₀, g (ψ p)<r p :=
    Filter.Tendsto.eventually_lt hcomp hr hgap'
  filter_upwards [self_mem_nhdsWithin, hψrel, hsmall] with p hp hrel hsmall
  exact hunique p hp (s p) (ψ p) (hs p hp).1 hrel (hs p hp).2 hsmall.le

/-- Local uniqueness transfers continuity to the selection itself, without
an input assumption that the selection is continuous. -/
theorem continuousWithinAt_of_local_branch
    (V : Set P) (s ψ : P → X) (p₀ : P) (Rel : P → X → Prop)
    (g : X → ℝ) (r : P → ℝ)
    (hg : Continuous g) (hr : ContinuousWithinAt r V p₀)
    (hψ : ContinuousWithinAt ψ V p₀) (hsame : ψ p₀=s p₀)
    (hgap : g (s p₀)<r p₀)
    (hs : ∀ p∈V, Rel p (s p) ∧ g (s p)≤r p)
    (hψrel : ∀ᶠ p in 𝓝[V] p₀, Rel p (ψ p))
    (hunique : ∀ p∈V, ∀ x y : X,
      Rel p x → Rel p y → g x≤r p → g y≤r p → x=y) :
    ContinuousWithinAt s V p₀ := by
  have heq := eventuallyEq_of_local_branch V s ψ p₀ Rel g r hg hr hψ
    hsame hgap hs hψrel hunique
  exact hψ.congr_of_eventuallyEq heq hsame.symm

/-- Pointwise local branches and a strict uniqueness margin give continuity
of any selected solution on the whole explicit admissible parameter subset. -/
theorem continuousOn_of_local_branches
    (V : Set P) (s : P → X) (Rel : P → X → Prop)
    (g : X → ℝ) (r : P → ℝ)
    (hg : Continuous g) (hr : ContinuousOn r V)
    (hs : ∀ p∈V, Rel p (s p)) (hgap : ∀ p∈V, g (s p)<r p)
    (hunique : ∀ p∈V, ∀ x y : X,
      Rel p x → Rel p y → g x≤r p → g y≤r p → x=y)
    (hbranch : ∀ p∈V, ∃ ψ : P → X, ψ p=s p ∧
      ContinuousWithinAt ψ V p ∧ ∀ᶠ q in 𝓝[V] p, Rel q (ψ q)) :
    ContinuousOn s V := by
  intro p hp
  obtain ⟨ψ, hsame, hψ, hψrel⟩ := hbranch p hp
  exact continuousWithinAt_of_local_branch V s ψ p Rel g r hg (hr p hp)
    hψ hsame (hgap p hp) (fun q hq => ⟨hs q hq,(hgap q hq).le⟩)
    hψrel hunique

/-- A uniform bound with constant K and a larger uniqueness constant R supply
the strict margin, even while the positive scale varies with the parameter. -/
theorem continuousOn_of_uniform_bound
    (V : Set P) (s : P → X) (Rel : P → X → Prop)
    (g : X → ℝ) (δ : P → ℝ) {K R : ℝ}
    (hg : Continuous g) (hδ : ContinuousOn δ V)
    (hpos : ∀ p∈V, 0<δ p) (hKR : K<R)
    (hs : ∀ p∈V, Rel p (s p)) (hbound : ∀ p∈V, g (s p)≤K*δ p)
    (hunique : ∀ p∈V, ∀ x y : X,
      Rel p x → Rel p y → g x≤R*δ p → g y≤R*δ p → x=y)
    (hbranch : ∀ p∈V, ∃ ψ : P → X, ψ p=s p ∧
      ContinuousWithinAt ψ V p ∧ ∀ᶠ q in 𝓝[V] p, Rel q (ψ q)) :
    ContinuousOn s V := by
  apply continuousOn_of_local_branches V s Rel g (fun p => R*δ p) hg
    (continuousOn_const.mul hδ) hs ?_ hunique hbranch
  intro p hp
  exact (hbound p hp).trans_lt (mul_lt_mul_of_pos_right hKR (hpos p hp))

end PDELibNextR46.SelectionContinuity
