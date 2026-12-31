module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify2380 : validBlock fastDb fastHints 38048 2380 6 = true := by rfl
theorem verify2386 : validBlock fastDb fastHints 38048 2386 4 = true := by rfl
theorem verify2390 : validBlock fastDb fastHints 38048 2390 7 = true := by rfl
theorem verify2397 : validBlock fastDb fastHints 38048 2397 4 = true := by rfl
theorem verify2401 : validBlock fastDb fastHints 38048 2401 1 = true := by rfl
theorem verify2402 : validBlock fastDb fastHints 38048 2402 2 = true := by rfl
theorem verify2404 : validBlock fastDb fastHints 38048 2404 6 = true := by rfl
theorem verify2410 : validBlock fastDb fastHints 38048 2410 3 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
