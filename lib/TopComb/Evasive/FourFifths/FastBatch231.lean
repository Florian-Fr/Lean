module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify41856 : validBlock fastDb fastHints 38048 41856 10 = true := by rfl
theorem verify41866 : validBlock fastDb fastHints 38048 41866 21 = true := by rfl
theorem verify41887 : validBlock fastDb fastHints 38048 41887 10 = true := by rfl
theorem verify41897 : validBlock fastDb fastHints 38048 41897 10 = true := by rfl
theorem verify41907 : validBlock fastDb fastHints 38048 41907 39 = true := by rfl
theorem verify41946 : validBlock fastDb fastHints 38048 41946 23 = true := by rfl
theorem verify41969 : validBlock fastDb fastHints 38048 41969 17 = true := by rfl
theorem verify41986 : validBlock fastDb fastHints 38048 41986 29 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
