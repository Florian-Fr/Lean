module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify26124 : validBlock fastDb fastHints 38048 26124 11 = true := by rfl
theorem verify26135 : validBlock fastDb fastHints 38048 26135 18 = true := by rfl
theorem verify26153 : validBlock fastDb fastHints 38048 26153 10 = true := by rfl
theorem verify26163 : validBlock fastDb fastHints 38048 26163 20 = true := by rfl
theorem verify26183 : validBlock fastDb fastHints 38048 26183 6 = true := by rfl
theorem verify26189 : validBlock fastDb fastHints 38048 26189 8 = true := by rfl
theorem verify26197 : validBlock fastDb fastHints 38048 26197 8 = true := by rfl
theorem verify26205 : validBlock fastDb fastHints 38048 26205 13 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
