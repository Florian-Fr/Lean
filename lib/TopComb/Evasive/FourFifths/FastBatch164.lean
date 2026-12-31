module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify28029 : validBlock fastDb fastHints 38048 28029 11 = true := by rfl
theorem verify28040 : validBlock fastDb fastHints 38048 28040 24 = true := by rfl
theorem verify28064 : validBlock fastDb fastHints 38048 28064 10 = true := by rfl
theorem verify28074 : validBlock fastDb fastHints 38048 28074 10 = true := by rfl
theorem verify28084 : validBlock fastDb fastHints 38048 28084 22 = true := by rfl
theorem verify28106 : validBlock fastDb fastHints 38048 28106 12 = true := by rfl
theorem verify28118 : validBlock fastDb fastHints 38048 28118 10 = true := by rfl
theorem verify28128 : validBlock fastDb fastHints 38048 28128 16 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
