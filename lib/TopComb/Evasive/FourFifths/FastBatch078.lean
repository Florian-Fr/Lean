module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify16095 : validBlock fastDb fastHints 38048 16095 12 = true := by rfl
theorem verify16107 : validBlock fastDb fastHints 38048 16107 15 = true := by rfl
theorem verify16122 : validBlock fastDb fastHints 38048 16122 12 = true := by rfl
theorem verify16134 : validBlock fastDb fastHints 38048 16134 10 = true := by rfl
theorem verify16144 : validBlock fastDb fastHints 38048 16144 128 = true := by rfl
theorem verify16272 : validBlock fastDb fastHints 38048 16272 128 = true := by rfl
theorem verify16400 : validBlock fastDb fastHints 38048 16400 128 = true := by rfl
theorem verify16528 : validBlock fastDb fastHints 38048 16528 128 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
