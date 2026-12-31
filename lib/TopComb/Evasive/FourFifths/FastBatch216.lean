module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify39783 : validBlock fastDb fastHints 38048 39783 10 = true := by rfl
theorem verify39793 : validBlock fastDb fastHints 38048 39793 12 = true := by rfl
theorem verify39805 : validBlock fastDb fastHints 38048 39805 17 = true := by rfl
theorem verify39822 : validBlock fastDb fastHints 38048 39822 18 = true := by rfl
theorem verify39840 : validBlock fastDb fastHints 38048 39840 48 = true := by rfl
theorem verify39888 : validBlock fastDb fastHints 38048 39888 12 = true := by rfl
theorem verify39900 : validBlock fastDb fastHints 38048 39900 8 = true := by rfl
theorem verify39908 : validBlock fastDb fastHints 38048 39908 33 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
