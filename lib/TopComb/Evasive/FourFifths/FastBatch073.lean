module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify12510 : validBlock fastDb fastHints 38048 12510 128 = true := by rfl
theorem verify12638 : validBlock fastDb fastHints 38048 12638 128 = true := by rfl
theorem verify12766 : validBlock fastDb fastHints 38048 12766 128 = true := by rfl
theorem verify12894 : validBlock fastDb fastHints 38048 12894 128 = true := by rfl
theorem verify13022 : validBlock fastDb fastHints 38048 13022 128 = true := by rfl
theorem verify13150 : validBlock fastDb fastHints 38048 13150 128 = true := by rfl
theorem verify13278 : validBlock fastDb fastHints 38048 13278 128 = true := by rfl
theorem verify13406 : validBlock fastDb fastHints 38048 13406 128 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
