module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify2339 : validBlock fastDb fastHints 38048 2339 2 = true := by rfl
theorem verify2341 : validBlock fastDb fastHints 38048 2341 3 = true := by rfl
theorem verify2344 : validBlock fastDb fastHints 38048 2344 5 = true := by rfl
theorem verify2349 : validBlock fastDb fastHints 38048 2349 11 = true := by rfl
theorem verify2360 : validBlock fastDb fastHints 38048 2360 8 = true := by rfl
theorem verify2368 : validBlock fastDb fastHints 38048 2368 2 = true := by rfl
theorem verify2370 : validBlock fastDb fastHints 38048 2370 4 = true := by rfl
theorem verify2374 : validBlock fastDb fastHints 38048 2374 6 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
