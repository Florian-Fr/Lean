module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify21255 : validBlock fastDb fastHints 38048 21255 18 = true := by rfl
theorem verify21273 : validBlock fastDb fastHints 38048 21273 43 = true := by rfl
theorem verify21316 : validBlock fastDb fastHints 38048 21316 35 = true := by rfl
theorem verify21351 : validBlock fastDb fastHints 38048 21351 12 = true := by rfl
theorem verify21363 : validBlock fastDb fastHints 38048 21363 6 = true := by rfl
theorem verify21369 : validBlock fastDb fastHints 38048 21369 6 = true := by rfl
theorem verify21375 : validBlock fastDb fastHints 38048 21375 17 = true := by rfl
theorem verify21392 : validBlock fastDb fastHints 38048 21392 18 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
