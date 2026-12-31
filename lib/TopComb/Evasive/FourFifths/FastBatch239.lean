module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify43087 : validBlock fastDb fastHints 38048 43087 8 = true := by rfl
theorem verify43095 : validBlock fastDb fastHints 38048 43095 22 = true := by rfl
theorem verify43117 : validBlock fastDb fastHints 38048 43117 44 = true := by rfl
theorem verify43161 : validBlock fastDb fastHints 38048 43161 49 = true := by rfl
theorem verify43210 : validBlock fastDb fastHints 38048 43210 42 = true := by rfl
theorem verify43252 : validBlock fastDb fastHints 38048 43252 38 = true := by rfl
theorem verify43290 : validBlock fastDb fastHints 38048 43290 26 = true := by rfl
theorem verify43316 : validBlock fastDb fastHints 38048 43316 33 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
