module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify41241 : validBlock fastDb fastHints 38048 41241 21 = true := by rfl
theorem verify41262 : validBlock fastDb fastHints 38048 41262 21 = true := by rfl
theorem verify41283 : validBlock fastDb fastHints 38048 41283 18 = true := by rfl
theorem verify41301 : validBlock fastDb fastHints 38048 41301 11 = true := by rfl
theorem verify41312 : validBlock fastDb fastHints 38048 41312 9 = true := by rfl
theorem verify41321 : validBlock fastDb fastHints 38048 41321 9 = true := by rfl
theorem verify41330 : validBlock fastDb fastHints 38048 41330 19 = true := by rfl
theorem verify41349 : validBlock fastDb fastHints 38048 41349 128 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
