module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify38296 : validBlock fastDb fastHints 38048 38296 14 = true := by rfl
theorem verify38310 : validBlock fastDb fastHints 38048 38310 24 = true := by rfl
theorem verify38334 : validBlock fastDb fastHints 38048 38334 14 = true := by rfl
theorem verify38348 : validBlock fastDb fastHints 38048 38348 17 = true := by rfl
theorem verify38365 : validBlock fastDb fastHints 38048 38365 12 = true := by rfl
theorem verify38377 : validBlock fastDb fastHints 38048 38377 128 = true := by rfl
theorem verify38505 : validBlock fastDb fastHints 38048 38505 128 = true := by rfl
theorem verify38633 : validBlock fastDb fastHints 38048 38633 128 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
