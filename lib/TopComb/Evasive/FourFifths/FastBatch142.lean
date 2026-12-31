module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify25953 : validBlock fastDb fastHints 38048 25953 7 = true := by rfl
theorem verify25960 : validBlock fastDb fastHints 38048 25960 8 = true := by rfl
theorem verify25968 : validBlock fastDb fastHints 38048 25968 10 = true := by rfl
theorem verify25978 : validBlock fastDb fastHints 38048 25978 11 = true := by rfl
theorem verify25989 : validBlock fastDb fastHints 38048 25989 13 = true := by rfl
theorem verify26002 : validBlock fastDb fastHints 38048 26002 12 = true := by rfl
theorem verify26014 : validBlock fastDb fastHints 38048 26014 7 = true := by rfl
theorem verify26021 : validBlock fastDb fastHints 38048 26021 12 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
