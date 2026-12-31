module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify502 : validBlock fastDb fastHints 38048 502 7 = true := by rfl
theorem verify509 : validBlock fastDb fastHints 38048 509 8 = true := by rfl
theorem verify517 : validBlock fastDb fastHints 38048 517 8 = true := by rfl
theorem verify525 : validBlock fastDb fastHints 38048 525 5 = true := by rfl
theorem verify530 : validBlock fastDb fastHints 38048 530 6 = true := by rfl
theorem verify536 : validBlock fastDb fastHints 38048 536 6 = true := by rfl
theorem verify542 : validBlock fastDb fastHints 38048 542 7 = true := by rfl
theorem verify549 : validBlock fastDb fastHints 38048 549 9 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
