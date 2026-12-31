module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify26929 : validBlock fastDb fastHints 38048 26929 14 = true := by rfl
theorem verify26943 : validBlock fastDb fastHints 38048 26943 8 = true := by rfl
theorem verify26951 : validBlock fastDb fastHints 38048 26951 7 = true := by rfl
theorem verify26958 : validBlock fastDb fastHints 38048 26958 15 = true := by rfl
theorem verify26973 : validBlock fastDb fastHints 38048 26973 15 = true := by rfl
theorem verify26988 : validBlock fastDb fastHints 38048 26988 8 = true := by rfl
theorem verify26996 : validBlock fastDb fastHints 38048 26996 12 = true := by rfl
theorem verify27008 : validBlock fastDb fastHints 38048 27008 9 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
