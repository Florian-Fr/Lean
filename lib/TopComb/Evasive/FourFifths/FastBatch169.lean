module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify28462 : validBlock fastDb fastHints 38048 28462 11 = true := by rfl
theorem verify28473 : validBlock fastDb fastHints 38048 28473 8 = true := by rfl
theorem verify28481 : validBlock fastDb fastHints 38048 28481 6 = true := by rfl
theorem verify28487 : validBlock fastDb fastHints 38048 28487 6 = true := by rfl
theorem verify28493 : validBlock fastDb fastHints 38048 28493 8 = true := by rfl
theorem verify28501 : validBlock fastDb fastHints 38048 28501 10 = true := by rfl
theorem verify28511 : validBlock fastDb fastHints 38048 28511 7 = true := by rfl
theorem verify28518 : validBlock fastDb fastHints 38048 28518 13 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
