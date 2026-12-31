module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify44402 : validBlock fastDb fastHints 38048 44402 18 = true := by rfl
theorem verify44420 : validBlock fastDb fastHints 38048 44420 13 = true := by rfl
theorem verify44433 : validBlock fastDb fastHints 38048 44433 10 = true := by rfl
theorem verify44443 : validBlock fastDb fastHints 38048 44443 9 = true := by rfl
theorem verify44452 : validBlock fastDb fastHints 38048 44452 14 = true := by rfl
theorem verify44466 : validBlock fastDb fastHints 38048 44466 9 = true := by rfl
theorem verify44475 : validBlock fastDb fastHints 38048 44475 10 = true := by rfl
theorem verify44485 : validBlock fastDb fastHints 38048 44485 14 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
