module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify611 : validBlock fastDb fastHints 38048 611 9 = true := by rfl
theorem verify620 : validBlock fastDb fastHints 38048 620 3 = true := by rfl
theorem verify623 : validBlock fastDb fastHints 38048 623 5 = true := by rfl
theorem verify628 : validBlock fastDb fastHints 38048 628 3 = true := by rfl
theorem verify631 : validBlock fastDb fastHints 38048 631 4 = true := by rfl
theorem verify635 : validBlock fastDb fastHints 38048 635 9 = true := by rfl
theorem verify644 : validBlock fastDb fastHints 38048 644 4 = true := by rfl
theorem verify648 : validBlock fastDb fastHints 38048 648 4 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
