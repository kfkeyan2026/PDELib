module

public import PDELib.Analysis.DenseStrongLimit

/-! Compatibility names for the original LE1010 client. All proofs come from PDELib. -/
public section
namespace LE1007.DenseStrongLimit
export PDELib.Analysis.DenseStrongLimit
  (cauchySeq_of_dense exists_strong_limit strongLimit strongLimit_norm_le
   strongLimit_tendsto strongLimit_unique strongLimit_test_identity)
end LE1007.DenseStrongLimit
