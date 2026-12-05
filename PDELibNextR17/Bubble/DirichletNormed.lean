import PDELibNextR17.Bubble.DirichletComplement

/-!
# Canonical inherited normed instances for the public Dirichlet solver API

Original private PDELib R17 integration by OpenAI Codex /root.
These aliases select the existing uniform norms and inherited submodule
structures. They introduce no new norm or topology. They make operator norms
on the nested closed spaces available to downstream clients without repeating
local instance declarations. Preserve Mathlib authorship and private-use scope.
-/
noncomputable section
namespace PDELibNextR17.DirichletNormed

instance ambientGroup (δ T : ℝ) (ξ : ℂ) :
    NormedAddCommGroup (DirichletSpace.Ambient δ T ξ) := inferInstance

instance ambientModule (δ T : ℝ) (ξ : ℂ) :
    NormedSpace ℝ (DirichletSpace.Ambient δ T ξ) := inferInstance

instance dirichletGroup (δ T : ℝ) (ξ : ℂ) :
    NormedAddCommGroup (DirichletSpace.Space δ T ξ) := inferInstance

instance dirichletModule (δ T : ℝ) (ξ : ℂ) :
    NormedSpace ℝ (DirichletSpace.Space δ T ξ) := inferInstance

instance kernelGroup {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 2≤T) :
    NormedAddCommGroup (DirichletComplement.kernel hδ ξ hT) := inferInstance

instance kernelModule {δ T : ℝ} (hδ : 0<δ) (ξ : ℂ) (hT : 2≤T) :
    NormedSpace ℝ (DirichletComplement.kernel hδ ξ hT) := inferInstance

end PDELibNextR17.DirichletNormed
