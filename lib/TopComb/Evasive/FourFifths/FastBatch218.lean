module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify40060 : validBlock fastDb fastHints 38048 40060 16 = true := by rfl
theorem verify40076 : validBlock fastDb fastHints 38048 40076 26 = true := by rfl
theorem verify40102 : validBlock fastDb fastHints 38048 40102 24 = true := by rfl
theorem verify40126 : validBlock fastDb fastHints 38048 40126 8 = true := by rfl
theorem verify40134 : validBlock fastDb fastHints 38048 40134 13 = true := by rfl
theorem verify40147 : validBlock fastDb fastHints 38048 40147 12 = true := by rfl
theorem verify40159 : validBlock fastDb fastHints 38048 40159 11 = true := by rfl
theorem verify40170 : validBlock fastDb fastHints 38048 40170 7 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
