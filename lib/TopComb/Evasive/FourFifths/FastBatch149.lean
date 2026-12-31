module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify26601 : validBlock fastDb fastHints 38048 26601 12 = true := by rfl
theorem verify26613 : validBlock fastDb fastHints 38048 26613 13 = true := by rfl
theorem verify26626 : validBlock fastDb fastHints 38048 26626 11 = true := by rfl
theorem verify26637 : validBlock fastDb fastHints 38048 26637 11 = true := by rfl
theorem verify26648 : validBlock fastDb fastHints 38048 26648 11 = true := by rfl
theorem verify26659 : validBlock fastDb fastHints 38048 26659 17 = true := by rfl
theorem verify26676 : validBlock fastDb fastHints 38048 26676 5 = true := by rfl
theorem verify26681 : validBlock fastDb fastHints 38048 26681 10 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
