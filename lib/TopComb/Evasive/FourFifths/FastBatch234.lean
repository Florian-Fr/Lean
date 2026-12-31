module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify42372 : validBlock fastDb fastHints 38048 42372 14 = true := by rfl
theorem verify42386 : validBlock fastDb fastHints 38048 42386 32 = true := by rfl
theorem verify42418 : validBlock fastDb fastHints 38048 42418 16 = true := by rfl
theorem verify42434 : validBlock fastDb fastHints 38048 42434 11 = true := by rfl
theorem verify42445 : validBlock fastDb fastHints 38048 42445 12 = true := by rfl
theorem verify42457 : validBlock fastDb fastHints 38048 42457 18 = true := by rfl
theorem verify42475 : validBlock fastDb fastHints 38048 42475 7 = true := by rfl
theorem verify42482 : validBlock fastDb fastHints 38048 42482 32 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
