module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify22657 : validBlock fastDb fastHints 38048 22657 8 = true := by rfl
theorem verify22665 : validBlock fastDb fastHints 38048 22665 12 = true := by rfl
theorem verify22677 : validBlock fastDb fastHints 38048 22677 12 = true := by rfl
theorem verify22689 : validBlock fastDb fastHints 38048 22689 9 = true := by rfl
theorem verify22698 : validBlock fastDb fastHints 38048 22698 11 = true := by rfl
theorem verify22709 : validBlock fastDb fastHints 38048 22709 10 = true := by rfl
theorem verify22719 : validBlock fastDb fastHints 38048 22719 12 = true := by rfl
theorem verify22731 : validBlock fastDb fastHints 38048 22731 8 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
