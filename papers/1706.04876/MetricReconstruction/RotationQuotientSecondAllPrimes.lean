module

public import MetricReconstruction.RotationQuotientSecondOdd
public import MetricReconstruction.RotationQuotientSecondSplit
public import MetricReconstruction.RotationQuotientSecondSplitOdd

public section

/-! # Prime-exponent central extensions of binary simplex groups -/

namespace MetricReconstruction

/-- In sphere dimensions at least six, every central extension of the
binary simplex group by a kernel of prime exponent splits. -/
theorem binarySimplexCentralExtensionsSplit_of_six_le (n : ℕ) (hn : 6 ≤ n)
    (p : ℕ) (hp : p.Prime) : BinarySimplexCentralExtensionsSplit n p := by
  rcases hp.eq_two_or_odd with rfl | ho
  · exact exists_section_spinSimplex_of_central_kernel_pow_two n hn
  · exact exists_section_spinSimplex_of_central_kernel_odd n hn (Nat.odd_iff.mpr ho)

end MetricReconstruction
