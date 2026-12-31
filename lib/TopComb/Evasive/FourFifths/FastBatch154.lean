module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify27017 : validBlock fastDb fastHints 38048 27017 14 = true := by rfl
theorem verify27031 : validBlock fastDb fastHints 38048 27031 15 = true := by rfl
theorem verify27046 : validBlock fastDb fastHints 38048 27046 10 = true := by rfl
theorem verify27056 : validBlock fastDb fastHints 38048 27056 16 = true := by rfl
theorem verify27072 : validBlock fastDb fastHints 38048 27072 11 = true := by rfl
theorem verify27083 : validBlock fastDb fastHints 38048 27083 10 = true := by rfl
theorem verify27093 : validBlock fastDb fastHints 38048 27093 7 = true := by rfl
theorem verify27100 : validBlock fastDb fastHints 38048 27100 8 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
