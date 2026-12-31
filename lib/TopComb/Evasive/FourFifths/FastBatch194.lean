module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify36132 : validBlock fastDb fastHints 38048 36132 11 = true := by rfl
theorem verify36143 : validBlock fastDb fastHints 38048 36143 10 = true := by rfl
theorem verify36153 : validBlock fastDb fastHints 38048 36153 9 = true := by rfl
theorem verify36162 : validBlock fastDb fastHints 38048 36162 8 = true := by rfl
theorem verify36170 : validBlock fastDb fastHints 38048 36170 10 = true := by rfl
theorem verify36180 : validBlock fastDb fastHints 38048 36180 17 = true := by rfl
theorem verify36197 : validBlock fastDb fastHints 38048 36197 12 = true := by rfl
theorem verify36209 : validBlock fastDb fastHints 38048 36209 9 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
