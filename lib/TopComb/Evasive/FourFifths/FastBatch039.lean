module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify2126 : validBlock fastDb fastHints 38048 2126 4 = true := by rfl
theorem verify2130 : validBlock fastDb fastHints 38048 2130 2 = true := by rfl
theorem verify2132 : validBlock fastDb fastHints 38048 2132 3 = true := by rfl
theorem verify2135 : validBlock fastDb fastHints 38048 2135 7 = true := by rfl
theorem verify2142 : validBlock fastDb fastHints 38048 2142 2 = true := by rfl
theorem verify2144 : validBlock fastDb fastHints 38048 2144 4 = true := by rfl
theorem verify2148 : validBlock fastDb fastHints 38048 2148 3 = true := by rfl
theorem verify2151 : validBlock fastDb fastHints 38048 2151 2 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
