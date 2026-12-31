module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify2004 : validBlock fastDb fastHints 38048 2004 4 = true := by rfl
theorem verify2008 : validBlock fastDb fastHints 38048 2008 6 = true := by rfl
theorem verify2014 : validBlock fastDb fastHints 38048 2014 5 = true := by rfl
theorem verify2019 : validBlock fastDb fastHints 38048 2019 5 = true := by rfl
theorem verify2024 : validBlock fastDb fastHints 38048 2024 6 = true := by rfl
theorem verify2030 : validBlock fastDb fastHints 38048 2030 10 = true := by rfl
theorem verify2040 : validBlock fastDb fastHints 38048 2040 3 = true := by rfl
theorem verify2043 : validBlock fastDb fastHints 38048 2043 6 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
