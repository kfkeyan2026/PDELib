module

public import PDELib.External.OpenAI.Analysis.PDE.Variational.LocalEquation
public import PDELib.External.OpenAI.Analysis.PDE.Variational.WeakSolution
public import PDELib.External.OpenAI.Analysis.PDE.Variational.WeakGradient

/-! Variational solutions on the periodic cell with its specified Dirichlet part. -/
public section
namespace PDELib.Variational.CellProblem
export PDELib.External.OpenAI.Analysis.PDE.Variational (PeriodicTests PeriodicH10
  periodicValue periodicEnergy periodicLoad periodicValue_weak_derivative
  norm_periodicValue_le exists_unique_periodic_weak_solution exists_periodic_weak_solution
  periodic_weak_solution_bound exists_periodic_local_weak_solution)
end PDELib.Variational.CellProblem
