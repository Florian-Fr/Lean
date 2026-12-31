module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify7390 : validBlock fastDb fastHints 38048 7390 128 = true := by rfl
theorem verify7518 : validBlock fastDb fastHints 38048 7518 128 = true := by rfl
theorem verify7646 : validBlock fastDb fastHints 38048 7646 128 = true := by rfl
theorem verify7774 : validBlock fastDb fastHints 38048 7774 128 = true := by rfl
theorem verify7902 : validBlock fastDb fastHints 38048 7902 128 = true := by rfl
theorem verify8030 : validBlock fastDb fastHints 38048 8030 128 = true := by rfl
theorem verify8158 : validBlock fastDb fastHints 38048 8158 128 = true := by rfl
theorem verify8286 : validBlock fastDb fastHints 38048 8286 128 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
