module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify28992 : validBlock fastDb fastHints 38048 28992 6 = true := by rfl
theorem verify28998 : validBlock fastDb fastHints 38048 28998 10 = true := by rfl
theorem verify29008 : validBlock fastDb fastHints 38048 29008 11 = true := by rfl
theorem verify29019 : validBlock fastDb fastHints 38048 29019 15 = true := by rfl
theorem verify29034 : validBlock fastDb fastHints 38048 29034 8 = true := by rfl
theorem verify29042 : validBlock fastDb fastHints 38048 29042 7 = true := by rfl
theorem verify29049 : validBlock fastDb fastHints 38048 29049 8 = true := by rfl
theorem verify29057 : validBlock fastDb fastHints 38048 29057 10 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
