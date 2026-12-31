module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify23787 : validBlock fastDb fastHints 38048 23787 12 = true := by rfl
theorem verify23799 : validBlock fastDb fastHints 38048 23799 4 = true := by rfl
theorem verify23803 : validBlock fastDb fastHints 38048 23803 9 = true := by rfl
theorem verify23812 : validBlock fastDb fastHints 38048 23812 11 = true := by rfl
theorem verify23823 : validBlock fastDb fastHints 38048 23823 5 = true := by rfl
theorem verify23828 : validBlock fastDb fastHints 38048 23828 13 = true := by rfl
theorem verify23841 : validBlock fastDb fastHints 38048 23841 14 = true := by rfl
theorem verify23855 : validBlock fastDb fastHints 38048 23855 12 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
