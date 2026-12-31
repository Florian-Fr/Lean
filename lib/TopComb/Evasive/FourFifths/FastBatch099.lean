module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify22274 : validBlock fastDb fastHints 38048 22274 7 = true := by rfl
theorem verify22281 : validBlock fastDb fastHints 38048 22281 8 = true := by rfl
theorem verify22289 : validBlock fastDb fastHints 38048 22289 9 = true := by rfl
theorem verify22298 : validBlock fastDb fastHints 38048 22298 5 = true := by rfl
theorem verify22303 : validBlock fastDb fastHints 38048 22303 5 = true := by rfl
theorem verify22308 : validBlock fastDb fastHints 38048 22308 7 = true := by rfl
theorem verify22315 : validBlock fastDb fastHints 38048 22315 6 = true := by rfl
theorem verify22321 : validBlock fastDb fastHints 38048 22321 7 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
