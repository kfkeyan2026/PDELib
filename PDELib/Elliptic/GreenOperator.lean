module

public import PDELib.External.OpenAI.Analysis.PDE.Green.SecondGreen

/-! # Integral Green identities for variable coefficients

The first identity applies to a compactly supported test and coefficients with
zero column divergence. The second identity uses a regular bounded sublevel set,
symmetric coefficients, and vanishing normal quadratic form. 
给出以体积分和边界通量表示的 Green 恒等式入口。
-/

public section
namespace PDELib.Elliptic.GreenOperator

export PDELib.External.OpenAI.Analysis.PDE.Green
  (realFlux realFlux_divergence real_operator_green secondGreenFlux secondGreenFlux_divergence
   real_operator_second_green)

end PDELib.Elliptic.GreenOperator
