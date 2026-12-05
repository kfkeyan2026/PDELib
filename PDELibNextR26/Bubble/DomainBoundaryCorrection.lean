import PDELibNextR25.Bubble.DomainPoissonOperator
import PDELibNextR24.Bubble.GeneralDomainPoisson

/-!
# The actual bounded Perron boundary correction

Original private PDELib R26 proofs by OpenAI Codex /root. The map below uses
the accepted true Perron solver, not an assumed harmonic projection. Its
trace, norm and idempotence are proved from the physical extension theorem.
The last identity connects this map to the existing classical Poisson
construction, preserving the original sign of the logarithmic potential.
Retain inherited authorship and notices; personal research use only.
-/
noncomputable section
open Set
namespace PDELibNextR26.DomainBoundaryCorrection
open PDELibNextR7.MovingProjection
open PDELibNextR8.HarmonicLift
open PDELibNextR24.HarmonicSpatialDerivative

def correction (D : Domain) : C(closure D.region,ℝ) →L[ℝ] C(closure D.region,ℝ) :=
  1-(operator D).comp (boundaryTrace D)

@[simp] theorem correction_apply (D : Domain) (F : C(closure D.region,ℝ)) :
    correction D F=F-operator D (boundaryTrace D F) := rfl

theorem correction_norm_le (D : Domain) (F : C(closure D.region,ℝ)) :
    ‖correction D F‖≤2*‖F‖ := by
  rw [correction_apply]
  apply (norm_sub_le _ _).trans
  have htrace : ‖boundaryTrace D F‖≤‖F‖ := by
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (norm_boundaryTrace_le D) (norm_nonneg F))
  have hlift : ‖operator D (boundaryTrace D F)‖≤‖F‖ :=
    (norm_extend_le D _).trans htrace
  linarith

theorem norm_correction_le (D : Domain) : ‖correction D‖≤2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  exact correction_norm_le D

theorem correction_trace (D : Domain) (F : C(closure D.region,ℝ)) :
    boundaryTrace D (correction D F)=0 := by
  ext x
  change F ⟨x,frontier_subset_closure x.property⟩-
    extend D (boundaryTrace D F) ⟨x,frontier_subset_closure x.property⟩=0
  rw [extend_trace]
  exact sub_self _

theorem correction_mem_zeroTrace (D : Domain) (F : C(closure D.region,ℝ)) :
    correction D F∈PDELibNextR25.DomainPoissonOperator.zeroTrace D :=
  correction_trace D F

theorem correction_eq_self (D : Domain) {F : C(closure D.region,ℝ)}
    (hF : boundaryTrace D F=0) : correction D F=F := by
  rw [correction_apply,hF,map_zero,sub_zero]

theorem correction_idempotent (D : Domain) (F : C(closure D.region,ℝ)) :
    correction D (correction D F)=correction D F :=
  correction_eq_self D (correction_trace D F)

theorem operator_trace_eq_lift (D : Domain) {f : ℂ → ℝ}
    (hf : ContinuousOn f (frontier D.region)) (F : C(closure D.region,ℝ))
    (he : ∀x : frontier D.region,F ⟨x,frontier_subset_closure x.property⟩=f x)
    (z : closure D.region) : operator D (boundaryTrace D F) z=lift D f z := by
  have H := lift_spec D hf
  have E := PDELib.Elliptic.DomainPerron.envelope_eq D.isOpen D.compact H.1
    (g:=boundaryData D (boundaryTrace D F)) (fun x hx => by
      rw [show boundaryData D (boundaryTrace D F) x=
        F ⟨x,frontier_subset_closure hx⟩ from boundaryData_apply D _ ⟨x,hx⟩]
      exact (H.2 hx).trans (he ⟨x,hx⟩).symm)
  exact E z.property

theorem correction_eq_solution (D : Domain) (f : ℂ → ℝ)
    (hp : Continuous (PDELib.Elliptic.DiskPoisson.potential f))
    (P : C(closure D.region,ℝ))
    (hP : ∀x : closure D.region,P x=PDELib.Elliptic.DiskPoisson.potential f x)
    (z : closure D.region) :
    correction D P z=PDELibNextR24.GeneralDomainPoisson.solution D f 0 z := by
  have E := operator_trace_eq_lift D hp.neg.continuousOn (-P)
    (fun x => by change -P _ = -_; rw [hP]) z
  have E' : operator D (boundaryTrace D (-P))=
      -(operator D (boundaryTrace D P)) := by rw [map_neg,map_neg]
  rw [E'] at E
  change -operator D (boundaryTrace D P) z=
    lift D (fun x=>-PDELib.Elliptic.DiskPoisson.potential f x) z at E
  change P z-operator D (boundaryTrace D P) z=_
  rw [hP,sub_eq_add_neg,E]
  change _=PDELib.Elliptic.DiskPoisson.potential f z+
    lift D ((fun _ : ℂ => (0:ℝ))-PDELib.Elliptic.DiskPoisson.potential f) z
  have H : ((fun _ : ℂ => (0:ℝ))-PDELib.Elliptic.DiskPoisson.potential f)=
      (fun x=>-PDELib.Elliptic.DiskPoisson.potential f x) := by funext x; simp
  rw [H]

end PDELibNextR26.DomainBoundaryCorrection
