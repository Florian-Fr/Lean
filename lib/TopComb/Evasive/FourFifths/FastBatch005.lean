module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify924 : validBlock fastDb fastHints 38048 924 3 = true := by rfl
theorem verify927 : validBlock fastDb fastHints 38048 927 7 = true := by rfl
theorem verify934 : validBlock fastDb fastHints 38048 934 4 = true := by rfl
theorem verify938 : validBlock fastDb fastHints 38048 938 6 = true := by rfl
theorem verify944 : validBlock fastDb fastHints 38048 944 9 = true := by rfl
theorem verify953 : validBlock fastDb fastHints 38048 953 4 = true := by rfl
theorem verify957 : validBlock fastDb fastHints 38048 957 4 = true := by rfl
theorem verify961 : validBlock fastDb fastHints 38048 961 7 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
