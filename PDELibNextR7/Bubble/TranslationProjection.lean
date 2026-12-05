import PDELibNextR7.Bubble.TranslationGreen

/-!
# Explicit projection onto the translation-moment-free forcing space

Original private PDELib Lean proofs, 2026. The rank-one projection is constructed
from the actual translation solution `w`; positivity of its Gram denominator is
proved on every nondegenerate finite interval. The uniform inverse estimate is
in the norm of the projected source. No uniform bound for this projector on an
expanding interval, and no preservation of inner compact support, is asserted.
-/
noncomputable section
open Set MeasureTheory Real
namespace PDELibNextR7.TranslationProjection
open PDELibBubble.Jacobi PDELibNextR7.TranslationGreen

def gram (L T : ℝ) := prim L (w*w) T
def coefficient (L T : ℝ) (g : ℝ → ℝ) := prim L (w*g) T/gram L T
def project (L T : ℝ) (g : ℝ → ℝ) (t : ℝ) := g t-coefficient L T g*w t

theorem gram_pos {L T : ℝ} (hLT : L<T) : 0<gram L T := by
  apply intervalIntegral.integral_pos hLT (cw.mul cw).continuousOn
  · intro s _
    exact mul_nonneg (w_pos s).le (w_pos s).le
  · exact ⟨L,⟨le_rfl,hLT.le⟩,mul_pos (w_pos L) (w_pos L)⟩

theorem project_continuous (L T : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (project L T g) := hg.sub (continuous_const.mul cw)

theorem moment_project (L T : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    prim L (w*project L T g) T=prim L (w*g) T-coefficient L T g*gram L T := by
  have E : w*project L T g=(w*g)-fun s => coefficient L T g*(w*w) s := by
    funext s;simp [project];ring
  rw [E]
  unfold prim
  simp only [Pi.sub_apply]
  have hi : IntervalIntegrable (fun s => coefficient L T g*(w*w) s) volume L T :=
    ((continuous_const.mul (cw.mul cw)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub ((cw.mul hg).intervalIntegrable _ _)
    hi,intervalIntegral.integral_const_mul]
  rfl

theorem moment_zero {L T : ℝ} (hLT : L<T) {g : ℝ → ℝ} (hg : Continuous g) :
    prim L (w*project L T g) T=0 := by
  rw [moment_project L T hg]
  unfold coefficient
  field_simp [(gram_pos hLT).ne']
  ring

theorem coefficient_zero_of_moment (L T : ℝ) {g : ℝ → ℝ}
    (hm : prim L (w*g) T=0) : coefficient L T g=0 := by simp [coefficient,hm]

theorem project_eq_self_of_moment (L T : ℝ) {g : ℝ → ℝ}
    (hm : prim L (w*g) T=0) : project L T g=g := by
  funext t;simp [project,coefficient_zero_of_moment L T hm]

theorem idempotent {L T : ℝ} (hLT : L<T) {g : ℝ → ℝ} (hg : Continuous g) :
    project L T (project L T g)=project L T g :=
  project_eq_self_of_moment L T (moment_zero hLT hg)

theorem project_mode {L T : ℝ} (hLT : L<T) : project L T w=0 := by
  have C : coefficient L T w=1 := by
    unfold coefficient gram
    exact div_self (gram_pos hLT).ne'
  funext t;simp [project,C]

/-- Concrete projected Dirichlet inverse for arbitrary continuous forcing. -/
def inverse (L T : ℝ) (g : ℝ → ℝ) := TranslationGreen.inverse L T (project L T g)

theorem trace (L T : ℝ) (g : ℝ → ℝ) : inverse L T g T=0 :=
  TranslationGreen.trace L T _

theorem right_inverse (L T t : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    deriv (deriv (inverse L T g)) t+(2*p t-1)*inverse L T g t=
      g t-coefficient L T g*w t :=
  TranslationGreen.right_inverse L T t (project_continuous L T hg)

theorem uniform_bound {L T t : ℝ} (hLT : L<T) (hl : L≤t) (ht : t≤T)
    {g : ℝ → ℝ} (hg : Continuous g) :
    |inverse L T g t|≤3*TranslationGreen.size L T (project L T g) :=
  TranslationGreen.uniform_bound hl ht (project_continuous L T hg) (moment_zero hLT hg)

end PDELibNextR7.TranslationProjection
