module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify28290 : validBlock fastDb fastHints 38048 28290 12 = true := by rfl
theorem verify28302 : validBlock fastDb fastHints 38048 28302 14 = true := by rfl
theorem verify28316 : validBlock fastDb fastHints 38048 28316 13 = true := by rfl
theorem verify28329 : validBlock fastDb fastHints 38048 28329 15 = true := by rfl
theorem verify28344 : validBlock fastDb fastHints 38048 28344 9 = true := by rfl
theorem verify28353 : validBlock fastDb fastHints 38048 28353 9 = true := by rfl
theorem verify28362 : validBlock fastDb fastHints 38048 28362 8 = true := by rfl
theorem verify28370 : validBlock fastDb fastHints 38048 28370 10 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
