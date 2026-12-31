module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify21410 : validBlock fastDb fastHints 38048 21410 34 = true := by rfl
theorem verify21444 : validBlock fastDb fastHints 38048 21444 18 = true := by rfl
theorem verify21462 : validBlock fastDb fastHints 38048 21462 9 = true := by rfl
theorem verify21471 : validBlock fastDb fastHints 38048 21471 24 = true := by rfl
theorem verify21495 : validBlock fastDb fastHints 38048 21495 17 = true := by rfl
theorem verify21512 : validBlock fastDb fastHints 38048 21512 10 = true := by rfl
theorem verify21522 : validBlock fastDb fastHints 38048 21522 7 = true := by rfl
theorem verify21529 : validBlock fastDb fastHints 38048 21529 8 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
