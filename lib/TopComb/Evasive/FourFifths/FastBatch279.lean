module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify51134 : validBlock fastDb fastHints 38048 51134 27 = true := by rfl
theorem verify51161 : validBlock fastDb fastHints 38048 51161 27 = true := by rfl
theorem verify51188 : validBlock fastDb fastHints 38048 51188 30 = true := by rfl
theorem verify51218 : validBlock fastDb fastHints 38048 51218 19 = true := by rfl
theorem verify51237 : validBlock fastDb fastHints 38048 51237 28 = true := by rfl
theorem verify51265 : validBlock fastDb fastHints 38048 51265 24 = true := by rfl
theorem verify51289 : validBlock fastDb fastHints 38048 51289 57 = true := by rfl
theorem verify51346 : validBlock fastDb fastHints 38048 51346 23 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
