module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify22205 : validBlock fastDb fastHints 38048 22205 7 = true := by rfl
theorem verify22212 : validBlock fastDb fastHints 38048 22212 8 = true := by rfl
theorem verify22220 : validBlock fastDb fastHints 38048 22220 6 = true := by rfl
theorem verify22226 : validBlock fastDb fastHints 38048 22226 11 = true := by rfl
theorem verify22237 : validBlock fastDb fastHints 38048 22237 6 = true := by rfl
theorem verify22243 : validBlock fastDb fastHints 38048 22243 14 = true := by rfl
theorem verify22257 : validBlock fastDb fastHints 38048 22257 12 = true := by rfl
theorem verify22269 : validBlock fastDb fastHints 38048 22269 5 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
