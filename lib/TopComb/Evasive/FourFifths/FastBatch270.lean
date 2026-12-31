module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify47270 : validBlock fastDb fastHints 38048 47270 14 = true := by rfl
theorem verify47284 : validBlock fastDb fastHints 38048 47284 17 = true := by rfl
theorem verify47301 : validBlock fastDb fastHints 38048 47301 13 = true := by rfl
theorem verify47314 : validBlock fastDb fastHints 38048 47314 18 = true := by rfl
theorem verify47332 : validBlock fastDb fastHints 38048 47332 12 = true := by rfl
theorem verify47344 : validBlock fastDb fastHints 38048 47344 14 = true := by rfl
theorem verify47358 : validBlock fastDb fastHints 38048 47358 15 = true := by rfl
theorem verify47373 : validBlock fastDb fastHints 38048 47373 14 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
