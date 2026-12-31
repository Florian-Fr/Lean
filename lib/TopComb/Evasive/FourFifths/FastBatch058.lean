module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify2729 : validBlock fastDb fastHints 38048 2729 3 = true := by rfl
theorem verify2732 : validBlock fastDb fastHints 38048 2732 11 = true := by rfl
theorem verify2743 : validBlock fastDb fastHints 38048 2743 8 = true := by rfl
theorem verify2751 : validBlock fastDb fastHints 38048 2751 3 = true := by rfl
theorem verify2754 : validBlock fastDb fastHints 38048 2754 3 = true := by rfl
theorem verify2757 : validBlock fastDb fastHints 38048 2757 5 = true := by rfl
theorem verify2762 : validBlock fastDb fastHints 38048 2762 2 = true := by rfl
theorem verify2764 : validBlock fastDb fastHints 38048 2764 3 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
