module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify45401 : validBlock fastDb fastHints 38048 45401 6 = true := by rfl
theorem verify45407 : validBlock fastDb fastHints 38048 45407 12 = true := by rfl
theorem verify45419 : validBlock fastDb fastHints 38048 45419 11 = true := by rfl
theorem verify45430 : validBlock fastDb fastHints 38048 45430 13 = true := by rfl
theorem verify45443 : validBlock fastDb fastHints 38048 45443 13 = true := by rfl
theorem verify45456 : validBlock fastDb fastHints 38048 45456 18 = true := by rfl
theorem verify45474 : validBlock fastDb fastHints 38048 45474 14 = true := by rfl
theorem verify45488 : validBlock fastDb fastHints 38048 45488 8 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
