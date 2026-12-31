module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify22538 : validBlock fastDb fastHints 38048 22538 7 = true := by rfl
theorem verify22545 : validBlock fastDb fastHints 38048 22545 8 = true := by rfl
theorem verify22553 : validBlock fastDb fastHints 38048 22553 5 = true := by rfl
theorem verify22558 : validBlock fastDb fastHints 38048 22558 7 = true := by rfl
theorem verify22565 : validBlock fastDb fastHints 38048 22565 5 = true := by rfl
theorem verify22570 : validBlock fastDb fastHints 38048 22570 12 = true := by rfl
theorem verify22582 : validBlock fastDb fastHints 38048 22582 7 = true := by rfl
theorem verify22589 : validBlock fastDb fastHints 38048 22589 4 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
