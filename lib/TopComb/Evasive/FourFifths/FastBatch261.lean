module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify46176 : validBlock fastDb fastHints 38048 46176 14 = true := by rfl
theorem verify46190 : validBlock fastDb fastHints 38048 46190 19 = true := by rfl
theorem verify46209 : validBlock fastDb fastHints 38048 46209 19 = true := by rfl
theorem verify46228 : validBlock fastDb fastHints 38048 46228 12 = true := by rfl
theorem verify46240 : validBlock fastDb fastHints 38048 46240 14 = true := by rfl
theorem verify46254 : validBlock fastDb fastHints 38048 46254 19 = true := by rfl
theorem verify46273 : validBlock fastDb fastHints 38048 46273 15 = true := by rfl
theorem verify46288 : validBlock fastDb fastHints 38048 46288 13 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
