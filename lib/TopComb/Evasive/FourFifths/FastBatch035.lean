module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify1969 : validBlock fastDb fastHints 38048 1969 5 = true := by rfl
theorem verify1974 : validBlock fastDb fastHints 38048 1974 4 = true := by rfl
theorem verify1978 : validBlock fastDb fastHints 38048 1978 3 = true := by rfl
theorem verify1981 : validBlock fastDb fastHints 38048 1981 3 = true := by rfl
theorem verify1984 : validBlock fastDb fastHints 38048 1984 5 = true := by rfl
theorem verify1989 : validBlock fastDb fastHints 38048 1989 5 = true := by rfl
theorem verify1994 : validBlock fastDb fastHints 38048 1994 6 = true := by rfl
theorem verify2000 : validBlock fastDb fastHints 38048 2000 4 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
