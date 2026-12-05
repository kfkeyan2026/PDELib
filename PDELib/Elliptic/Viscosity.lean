module

public import PDELib.External.DifferentialGeometry.Analysis.Viscosity.Comparison
public import PDELib.External.DifferentialGeometry.Analysis.Viscosity.Stability
public import PDELib.External.DifferentialGeometry.Analysis.Viscosity.SupConvolution

/-! Viscosity inequalities tested against smooth functions: locally uniform
stability, quadratic sup-convolution and transfer of upper tests, and parabolic
comparison with a smooth supersolution on a compact cylinder. 
给出抛物型粘性次解的光滑上解比较、局部一致极限及上卷积接口。
-/
public section
namespace PDELib.Elliptic.Viscosity
export PDELib.External.DifferentialGeometry.Analysis.Convex
  (supConvolutionOn supConvolutionOn_sub_mem_Icc_of_lipschitzOnWith
   tendstoUniformlyOn_supConvolutionOn_of_lipschitzOnWith exists_supConvolutionOn_eq_of_isCompact)
export PDELib.External.DifferentialGeometry.Analysis.Viscosity
  (upper_test_le_of_tendstoLocallyUniformlyOn lower_test_ge_of_tendstoLocallyUniformlyOn
   parabolic_comparison_with_smooth_supersolution linear_parabolic_comparison_with_smooth_supersolution
   le_zero_of_upper_test_supConvolutionOn nondivergence_le_of_upper_test_supConvolutionOn)
end PDELib.Elliptic.Viscosity
