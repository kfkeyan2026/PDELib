import PDELibNextR7.Nonlinear.ExponentialCorrection
import PDELibBubble.Disk

/-! Checked assembly of a Liouville correction into the actual Cartesian PDE.
Original private PDELib implementation, using mathlib calculus and the inherited
PDELibBubble Cartesian Laplacian. The hypotheses expose the physical inverse
identity, its norm, range regularity, and boundary behavior separately. This is
an assembly theorem, not a construction of the general-domain inverse. -/
noncomputable section
open Real Set BoundedContinuousFunction
namespace PDELibNextR7.Nonlinear.Exponential
open PDELibBubble.Disk

/-- Classical coordinate regularity sufficient for the explicitly defined Laplacian.
It imposes no PDE equation or estimate. -/
structure CartesianC2 (f : ℝ → ℝ → ℝ) : Prop where
  dx : ∀ x y, DifferentiableAt ℝ (fun s => f s y) x
  dy : ∀ x y, DifferentiableAt ℝ (fun s => f x s) y
  dxx : ∀ x y, DifferentiableAt ℝ (fun t => deriv (fun s => f s y) t) x
  dyy : ∀ x y, DifferentiableAt ℝ (fun t => deriv (fun s => f x s) t) y

theorem lap_add {U v : ℝ → ℝ → ℝ} (hU : CartesianC2 U) (hv : CartesianC2 v)
    (x y : ℝ) : lap (fun s t => U s t+v s t) x y=lap U x y+lap v x y := by
  have DX : (fun t => deriv (fun s => U s y+v s y) t)=
      fun t => deriv (fun s => U s y) t+deriv (fun s => v s y) t := by
    funext t
    exact deriv_add (hU.dx t y) (hv.dx t y)
  have DY : (fun t => deriv (fun s => U x s+v x s) t)=
      fun t => deriv (fun s => U x s) t+deriv (fun s => v x s) t := by
    funext t
    exact deriv_add (hU.dy x t) (hv.dy x t)
  unfold lap
  rw [DX,DY,deriv_fun_add (hU.dxx x y) (hv.dxx x y),deriv_fun_add (hU.dyy x y) (hv.dyy x y)]
  ring

/-- A correction solving the correctly signed linearized equation solves the original
PDE. This statement uses the actual Cartesian Laplacian rather than a formal symbol. -/
theorem correction_solves_pde {U v : ℝ → ℝ → ℝ} (hU : CartesianC2 U)
    (hv : CartesianC2 v) (lam x y : ℝ)
    (H : lap v x y+(lam*Real.exp (U x y))*v x y=
      -(lap U x y+lam*Real.exp (U x y))-(lam*Real.exp (U x y))*remainder (v x y)) :
    -lap (fun s t => U s t+v s t) x y=lam*Real.exp (U x y+v x y) := by
  rw [lap_add hU hv]
  have E := residual_decomposition lam (U x y) (v x y) (lap U x y) (lap v x y)
  linarith

/-- Exact PDE recovery from the signed inverse and the proved fixed-point equation.
The source `R` is the physical residual `ΔU+lam exp U`, with its identity checked on Ω.
Uniform control and construction of the signed inverse remain explicit obligations. -/
theorem fixedPoint_solves_pde
    (Ω : Set (ℝ × ℝ)) (lam : ℝ) (U : ℝ → ℝ → ℝ)
    (hU : CartesianC2 U) (c R v : (ℝ × ℝ) →ᵇ ℝ)
    (L : ((ℝ × ℝ) →ᵇ ℝ) →L[ℝ] ((ℝ × ℝ) →ᵇ ℝ)) (hv : ‖v‖≤1)
    (hc : ∀ z∈Ω, c z=lam*Real.exp (U z.1 z.2))
    (hR : ∀ z∈Ω, R z=lap U z.1 z.2+lam*Real.exp (U z.1 z.2))
    (hreg : CartesianC2 (fun x y => v (x,y)))
    (P : ((ℝ × ℝ) →ᵇ ℝ) → Prop) (hsource : P (R+nonlinearMap c v hv))
    (hInv : ∀ f : (ℝ × ℝ) →ᵇ ℝ, P f → ∀ z∈Ω,
      lap (fun x y => L f (x,y)) z.1 z.2+c z*L f z= -f z)
    (H : v=L R+L (nonlinearMap c v hv)) :
    ∀ z∈Ω, -lap (fun x y => U x y+v (x,y)) z.1 z.2=
      lam*Real.exp (U z.1 z.2+v z) := by
  have E : v=L (R+nonlinearMap c v hv) := by rw [map_add];exact H
  intro z hz
  have P := hInv (R+nonlinearMap c v hv) hsource z hz
  rw [←E] at P
  change lap (fun x y => v (x,y)) z.1 z.2+c z*v z=
    -(R z+c z*remainder (v z)) at P
  rw [hc z hz,hR z hz] at P
  apply correction_solves_pde hU hreg lam z.1 z.2
  simpa only [Prod.mk.eta,neg_add,sub_eq_add_neg] using P

/-- A complete conditional assembly theorem, with all analytic obligations visible.
The physical inverse is a signed right inverse on Ω for an explicit admissible
source predicate P (for example, an appropriate Hölder class). On that source
class its range has classical coordinate regularity and zero values on B. The
bootstrap obligation hsource concerns only sources of fixed-point solutions; it
does not impose C² regularity for all bounded continuous forcing. The true residual R is
acted on by L here, and the resulting correction has its quantitative norm bound.
Constructing such L uniformly for a moving center is a separate theorem. -/
theorem exists_classical_correction
    (Ω B : Set (ℝ × ℝ)) (lam θ : ℝ) (U : ℝ → ℝ → ℝ)
    (hθ : 0≤θ) (hθ1 : θ≤1) (hU : CartesianC2 U)
    (hUb : ∀ z∈B, U z.1 z.2=0) (c R : (ℝ × ℝ) →ᵇ ℝ)
    (L : ((ℝ × ℝ) →ᵇ ℝ) →L[ℝ] ((ℝ × ℝ) →ᵇ ℝ))
    (hc : ∀ z∈Ω, c z=lam*Real.exp (U z.1 z.2))
    (hR : ∀ z∈Ω, R z=lap U z.1 z.2+lam*Real.exp (U z.1 z.2))
    (P : ((ℝ × ℝ) →ᵇ ℝ) → Prop)
    (hsource : ∀ v : (ℝ × ℝ) →ᵇ ℝ, ∀ hv : ‖v‖≤θ,
      v=L (R+nonlinearMap c v (hv.trans hθ1)) → P (R+nonlinearMap c v (hv.trans hθ1)))
    (hreg : ∀ f : (ℝ × ℝ) →ᵇ ℝ, P f → CartesianC2 (fun x y => L f (x,y)))
    (hInv : ∀ f : (ℝ × ℝ) →ᵇ ℝ, P f → ∀ z∈Ω,
      lap (fun x y => L f (x,y)) z.1 z.2+c z*L f z= -f z)
    (hLb : ∀ f : (ℝ × ℝ) →ᵇ ℝ, ∀ z∈B, L f z=0)
    (hsmall : ‖L‖*‖c‖*Real.exp 1*θ≤1/2) (hres : ‖L‖*‖R‖≤θ/2) :
    ∃ v : (ℝ × ℝ) →ᵇ ℝ, ‖v‖≤θ ∧ ‖v‖≤2*‖L‖*‖R‖ ∧
      CartesianC2 (fun x y => v (x,y)) ∧
      (∀ z∈Ω, -lap (fun x y => U x y+v (x,y)) z.1 z.2=
        lam*Real.exp (U z.1 z.2+v z)) ∧
      (∀ z∈B, U z.1 z.2+v z=0) := by
  obtain ⟨v,hv,H,_unique⟩ := exists_unique_correction hθ hθ1 L c (L R) hsmall
    ((L.le_opNorm R).trans hres)
  have E : v=L (R+nonlinearMap c v (hv.trans hθ1)) := by rw [map_add];exact H
  have HP := hsource v hv E
  have Hreg : CartesianC2 (fun x y => v (x,y)) := by rw [E];exact hreg _ HP
  refine ⟨v,hv,?_,Hreg,?_,?_⟩
  · exact (correction_norm hθ1 L c (L R) v hv hsmall H).trans
      (by nlinarith [L.le_opNorm R])
  · exact fixedPoint_solves_pde Ω lam U hU c R v L (hv.trans hθ1) hc hR Hreg P HP hInv H
  · intro z hz
    rw [hUb z hz,zero_add]
    exact correction_boundary hθ1 L c (L R) v hv H B (hLb R) hLb z hz

end PDELibNextR7.Nonlinear.Exponential
