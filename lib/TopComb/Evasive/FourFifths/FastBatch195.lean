module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify36218 : validBlock fastDb fastHints 38048 36218 23 = true := by rfl
theorem verify36241 : validBlock fastDb fastHints 38048 36241 15 = true := by rfl
theorem verify36256 : validBlock fastDb fastHints 38048 36256 14 = true := by rfl
theorem verify36270 : validBlock fastDb fastHints 38048 36270 15 = true := by rfl
theorem verify36285 : validBlock fastDb fastHints 38048 36285 18 = true := by rfl
theorem verify36303 : validBlock fastDb fastHints 38048 36303 40 = true := by rfl
theorem verify36343 : validBlock fastDb fastHints 38048 36343 29 = true := by rfl
theorem verify36372 : validBlock fastDb fastHints 38048 36372 11 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
