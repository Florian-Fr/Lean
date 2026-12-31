module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify46445 : validBlock fastDb fastHints 38048 46445 16 = true := by rfl
theorem verify46461 : validBlock fastDb fastHints 38048 46461 15 = true := by rfl
theorem verify46476 : validBlock fastDb fastHints 38048 46476 11 = true := by rfl
theorem verify46487 : validBlock fastDb fastHints 38048 46487 12 = true := by rfl
theorem verify46499 : validBlock fastDb fastHints 38048 46499 12 = true := by rfl
theorem verify46511 : validBlock fastDb fastHints 38048 46511 15 = true := by rfl
theorem verify46526 : validBlock fastDb fastHints 38048 46526 26 = true := by rfl
theorem verify46552 : validBlock fastDb fastHints 38048 46552 17 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
