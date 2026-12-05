module

public import PDELib.External.HolomorphicAnosov.Analysis.Regularity.CampanatoPolynomialRegularity

/-! # Regularity from local polynomial approximation / 局部多项式逼近的正则性

The hypothesis is a pointwise remainder estimate of order n+α on balls
of a common local radius. The conclusion identifies the actual derivatives.
假设为逐点的多项式余项估计，结论给出 n 阶连续可微性和最高阶导数的局部 Hölder 界。 -/
@[expose] public section
open Set

namespace PDELib.Elliptic.Campanato

/-- Uniform local degree-n approximation implies Cⁿ regularity and a local
Hölder estimate on the n-th Fréchet derivative. -/
alias local_holder_jets :=
  PDELib.External.HolomorphicAnosov.campanato_uniform_polynomial_approximation_regularity

end PDELib.Elliptic.Campanato
