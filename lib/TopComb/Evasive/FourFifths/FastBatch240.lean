module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify43349 : validBlock fastDb fastHints 38048 43349 16 = true := by rfl
theorem verify43365 : validBlock fastDb fastHints 38048 43365 20 = true := by rfl
theorem verify43385 : validBlock fastDb fastHints 38048 43385 18 = true := by rfl
theorem verify43403 : validBlock fastDb fastHints 38048 43403 9 = true := by rfl
theorem verify43412 : validBlock fastDb fastHints 38048 43412 14 = true := by rfl
theorem verify43426 : validBlock fastDb fastHints 38048 43426 18 = true := by rfl
theorem verify43444 : validBlock fastDb fastHints 38048 43444 15 = true := by rfl
theorem verify43459 : validBlock fastDb fastHints 38048 43459 12 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
