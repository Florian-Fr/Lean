module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify24156 : validBlock fastDb fastHints 38048 24156 17 = true := by rfl
theorem verify24173 : validBlock fastDb fastHints 38048 24173 16 = true := by rfl
theorem verify24189 : validBlock fastDb fastHints 38048 24189 10 = true := by rfl
theorem verify24199 : validBlock fastDb fastHints 38048 24199 15 = true := by rfl
theorem verify24214 : validBlock fastDb fastHints 38048 24214 10 = true := by rfl
theorem verify24224 : validBlock fastDb fastHints 38048 24224 10 = true := by rfl
theorem verify24234 : validBlock fastDb fastHints 38048 24234 18 = true := by rfl
theorem verify24252 : validBlock fastDb fastHints 38048 24252 13 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
