import PDELibNextR47.Bubble.ParameterDomain
import PDELibNextR46.Bubble.FamilyContinuity

/-!
# Open parameter patches of the actual selected nonlinear family

Original private PDELib R47 proofs by OpenAI Codex /root. The field and
multiplier selection is the accepted R46 selection from the actual R41
physical-load family. A doubled interior margin puts the reference parameter
inside an open subset of its proved admissible set. Thus continuity holds in
the full existing physical parameter subtype near that reference point.
This is not openness in unconstrained Euclidean coordinates, a uniform patch
radius as the scale tends to zero, or differentiability of the original moments.
Inherited PDELib, Mathlib and upstream authors and notices are retained.
Personal research only; no external publication or transmission.
-/
noncomputable section
open Set Metric Filter
open scoped Topology
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
namespace PDELibNextR47.OpenFamily
open PDELibNextR7.MovingProjection
open PDELibNextR45.NonlinearBlock (State)
open PDELibNextR45.PhysicalEquation (Parameter total)
open PDELibNextR45.PhysicalBranch (IsState)
open PDELibNextR46.SelectedFamily

/-- The stronger interior margin makes relative continuity into continuity at
the reference point of the existing full physical parameter subtype. -/
theorem continuousAt_of_margin (D : Domain) {ρ M δ₀ : ℝ} (hρ : 0<ρ)
    {s : Parameter D → State D}
    (hc : ContinuousOn s (AdmissibleSet D ρ M δ₀))
    (p : Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀)
    (hmargin : ball p.1.val.val.2 (2*ρ)⊆D.region) :
    ContinuousAt s p := by
  obtain ⟨U,hUo,hUp,hUs⟩ :=
    ParameterDomain.exists_open_subset_admissible D hρ hp hmargin
  exact (hc p hp).continuousAt (Filter.mem_of_superset (hUo.mem_nhds hUp) hUs)

/-- The actual projected bubble plus correction is continuous at the same
reference parameter; this uses the actual Poisson field, not a substitute. -/
theorem total_continuousAt_of_margin (D : Domain) {ρ M δ₀ : ℝ} (hρ : 0<ρ)
    {s : Parameter D → State D}
    (hc : ContinuousOn (fun z => total D z.1 (s z).1) (AdmissibleSet D ρ M δ₀))
    (p : Parameter D) (hp : p∈AdmissibleSet D ρ M δ₀)
    (hmargin : ball p.1.val.val.2 (2*ρ)⊆D.region) :
    ContinuousAt (fun z => total D z.1 (s z).1) p := by
  obtain ⟨U,hUo,hUp,hUs⟩ :=
    ParameterDomain.exists_open_subset_admissible D hρ hp hmargin
  exact (hc p hp).continuousAt (Filter.mem_of_superset (hUo.mem_nhds hUp) hUs)

/-- A single actual old family admits open solution patches at every reference
point with doubled margin. All PDE, norm and uniqueness conclusions hold at
every parameter in the patch. Neither the solution nor its inverse is assumed. -/
theorem exists_open_family (D : Domain) {ρ M : ℝ} (hρ : 0<ρ) (hM : 0<M) :
    ∃ K δ₀ : ℝ, 0<K ∧ 0<δ₀ ∧ ∃ s : Parameter D → State D,
      HasFamily D ρ M K δ₀ s ∧
      ContinuousOn s (AdmissibleSet D ρ M δ₀) ∧
      ContinuousOn (fun z => total D z.1 (s z).1) (AdmissibleSet D ρ M δ₀) ∧
      ∀ p∈AdmissibleSet D ρ M δ₀, ball p.1.val.val.2 (2*ρ)⊆D.region →
        ContinuousAt s p ∧ ContinuousAt (fun z => total D z.1 (s z).1) p ∧
        ∃ U : Set (Parameter D), IsOpen U ∧ p∈U ∧
          U⊆AdmissibleSet D ρ M δ₀ ∧ ContinuousOn s U ∧
          ContinuousOn (fun z => total D z.1 (s z).1) U ∧
          ∀ q∈U, IsState D q (s q) ∧ ‖(s q).1‖+‖(s q).2‖≤K*q.1.val.val.1 ∧
            ∀ x : State D, IsState D q x → ‖x.1‖≤K*q.1.val.val.1 → x=s q := by
  obtain ⟨K,δ₀,hK,hδ₀,s,hs,hc,ht,hu⟩ :=
    PDELibNextR46.FamilyContinuity.exists_continuous_family D hρ hM
  refine ⟨K,δ₀,hK,hδ₀,s,hs,hc,ht,?_⟩
  intro p hp hm
  obtain ⟨U,hUo,hUp,hUs⟩ :=
    ParameterDomain.exists_open_subset_admissible D hρ hp hm
  refine ⟨continuousAt_of_margin D hρ hc p hp hm,
    total_continuousAt_of_margin D hρ ht p hp hm,
    U,hUo,hUp,hUs,hc.mono hUs,ht.mono hUs,?_⟩
  intro q hq
  exact ⟨(hs q (hUs hq)).2.2.1,(hs q (hUs hq)).2.1,hu q (hUs hq)⟩

/-- A continuous physical-parameter path through a margin point transports the
same chosen correction and all multipliers continuously. No smoothness of a
test field, a replacement moment, or a new branch selection is used. -/
theorem continuousAt_along_path (D : Domain) {ρ M δ₀ : ℝ} (hρ : 0<ρ)
    {s : Parameter D → State D}
    (hc : ContinuousOn s (AdmissibleSet D ρ M δ₀))
    {T : Type*} [TopologicalSpace T] (z : T → Parameter D) (t : T)
    (hz : ContinuousAt z t) (hp : z t∈AdmissibleSet D ρ M δ₀)
    (hm : ball (z t).1.val.val.2 (2*ρ)⊆D.region) :
    ContinuousAt (fun q => s (z q)) t :=
  (continuousAt_of_margin D hρ hc (z t) hp hm).comp hz

end PDELibNextR47.OpenFamily
