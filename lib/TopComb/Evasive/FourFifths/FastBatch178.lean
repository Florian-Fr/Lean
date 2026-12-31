module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify29135 : validBlock fastDb fastHints 38048 29135 8 = true := by rfl
theorem verify29143 : validBlock fastDb fastHints 38048 29143 6 = true := by rfl
theorem verify29149 : validBlock fastDb fastHints 38048 29149 7 = true := by rfl
theorem verify29156 : validBlock fastDb fastHints 38048 29156 8 = true := by rfl
theorem verify29164 : validBlock fastDb fastHints 38048 29164 7 = true := by rfl
theorem verify29171 : validBlock fastDb fastHints 38048 29171 9 = true := by rfl
theorem verify29180 : validBlock fastDb fastHints 38048 29180 9 = true := by rfl
theorem verify29189 : validBlock fastDb fastHints 38048 29189 128 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
