module

public import PDELib.Operators.Schur

/-! Compatibility names for the MultiPeak block-elimination proofs. -/
public section
namespace LEMultipeaks
export PDELib.Operators.Schur
  (schur_equations_iff schur_kernel_iff negative_block_complete_square
   negative_block_fibre_maximum schur_maximum_antitone)
end LEMultipeaks
