module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify46057 : validBlock fastDb fastHints 38048 46057 15 = true := by rfl
theorem verify46072 : validBlock fastDb fastHints 38048 46072 12 = true := by rfl
theorem verify46084 : validBlock fastDb fastHints 38048 46084 18 = true := by rfl
theorem verify46102 : validBlock fastDb fastHints 38048 46102 11 = true := by rfl
theorem verify46113 : validBlock fastDb fastHints 38048 46113 18 = true := by rfl
theorem verify46131 : validBlock fastDb fastHints 38048 46131 8 = true := by rfl
theorem verify46139 : validBlock fastDb fastHints 38048 46139 21 = true := by rfl
theorem verify46160 : validBlock fastDb fastHints 38048 46160 16 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
