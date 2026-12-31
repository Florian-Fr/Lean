module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify23223 : validBlock fastDb fastHints 38048 23223 6 = true := by rfl
theorem verify23229 : validBlock fastDb fastHints 38048 23229 5 = true := by rfl
theorem verify23234 : validBlock fastDb fastHints 38048 23234 8 = true := by rfl
theorem verify23242 : validBlock fastDb fastHints 38048 23242 10 = true := by rfl
theorem verify23252 : validBlock fastDb fastHints 38048 23252 19 = true := by rfl
theorem verify23271 : validBlock fastDb fastHints 38048 23271 8 = true := by rfl
theorem verify23279 : validBlock fastDb fastHints 38048 23279 7 = true := by rfl
theorem verify23286 : validBlock fastDb fastHints 38048 23286 10 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
