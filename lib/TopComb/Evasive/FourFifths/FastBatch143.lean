module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify26033 : validBlock fastDb fastHints 38048 26033 7 = true := by rfl
theorem verify26040 : validBlock fastDb fastHints 38048 26040 4 = true := by rfl
theorem verify26044 : validBlock fastDb fastHints 38048 26044 11 = true := by rfl
theorem verify26055 : validBlock fastDb fastHints 38048 26055 20 = true := by rfl
theorem verify26075 : validBlock fastDb fastHints 38048 26075 21 = true := by rfl
theorem verify26096 : validBlock fastDb fastHints 38048 26096 8 = true := by rfl
theorem verify26104 : validBlock fastDb fastHints 38048 26104 10 = true := by rfl
theorem verify26114 : validBlock fastDb fastHints 38048 26114 10 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
