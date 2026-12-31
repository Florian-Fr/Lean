module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify47484 : validBlock fastDb fastHints 38048 47484 21 = true := by rfl
theorem verify47505 : validBlock fastDb fastHints 38048 47505 11 = true := by rfl
theorem verify47516 : validBlock fastDb fastHints 38048 47516 14 = true := by rfl
theorem verify47530 : validBlock fastDb fastHints 38048 47530 10 = true := by rfl
theorem verify47540 : validBlock fastDb fastHints 38048 47540 9 = true := by rfl
theorem verify47549 : validBlock fastDb fastHints 38048 47549 13 = true := by rfl
theorem verify47562 : validBlock fastDb fastHints 38048 47562 19 = true := by rfl
theorem verify47581 : validBlock fastDb fastHints 38048 47581 10 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
