module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify35339 : validBlock fastDb fastHints 38048 35339 14 = true := by rfl
theorem verify35353 : validBlock fastDb fastHints 38048 35353 31 = true := by rfl
theorem verify35384 : validBlock fastDb fastHints 38048 35384 24 = true := by rfl
theorem verify35408 : validBlock fastDb fastHints 38048 35408 19 = true := by rfl
theorem verify35427 : validBlock fastDb fastHints 38048 35427 9 = true := by rfl
theorem verify35436 : validBlock fastDb fastHints 38048 35436 9 = true := by rfl
theorem verify35445 : validBlock fastDb fastHints 38048 35445 14 = true := by rfl
theorem verify35459 : validBlock fastDb fastHints 38048 35459 13 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
