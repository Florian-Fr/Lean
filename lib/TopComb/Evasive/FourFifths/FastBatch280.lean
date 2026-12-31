module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify51369 : validBlock fastDb fastHints 38048 51369 34 = true := by rfl
theorem verify51403 : validBlock fastDb fastHints 38048 51403 26 = true := by rfl
theorem verify51429 : validBlock fastDb fastHints 38048 51429 17 = true := by rfl
theorem verify51446 : validBlock fastDb fastHints 38048 51446 50 = true := by rfl
theorem verify51496 : validBlock fastDb fastHints 38048 51496 13 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
