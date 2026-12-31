module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify31365 : validBlock fastDb fastHints 38048 31365 128 = true := by rfl
theorem verify31493 : validBlock fastDb fastHints 38048 31493 128 = true := by rfl
theorem verify31621 : validBlock fastDb fastHints 38048 31621 128 = true := by rfl
theorem verify31749 : validBlock fastDb fastHints 38048 31749 128 = true := by rfl
theorem verify31877 : validBlock fastDb fastHints 38048 31877 128 = true := by rfl
theorem verify32005 : validBlock fastDb fastHints 38048 32005 128 = true := by rfl
theorem verify32133 : validBlock fastDb fastHints 38048 32133 128 = true := by rfl
theorem verify32261 : validBlock fastDb fastHints 38048 32261 128 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
