module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify45611 : validBlock fastDb fastHints 38048 45611 14 = true := by rfl
theorem verify45625 : validBlock fastDb fastHints 38048 45625 19 = true := by rfl
theorem verify45644 : validBlock fastDb fastHints 38048 45644 25 = true := by rfl
theorem verify45669 : validBlock fastDb fastHints 38048 45669 14 = true := by rfl
theorem verify45683 : validBlock fastDb fastHints 38048 45683 9 = true := by rfl
theorem verify45692 : validBlock fastDb fastHints 38048 45692 63 = true := by rfl
theorem verify45755 : validBlock fastDb fastHints 38048 45755 29 = true := by rfl
theorem verify45784 : validBlock fastDb fastHints 38048 45784 27 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
