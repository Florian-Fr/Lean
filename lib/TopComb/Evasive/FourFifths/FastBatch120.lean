module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify23867 : validBlock fastDb fastHints 38048 23867 9 = true := by rfl
theorem verify23876 : validBlock fastDb fastHints 38048 23876 5 = true := by rfl
theorem verify23881 : validBlock fastDb fastHints 38048 23881 6 = true := by rfl
theorem verify23887 : validBlock fastDb fastHints 38048 23887 6 = true := by rfl
theorem verify23893 : validBlock fastDb fastHints 38048 23893 6 = true := by rfl
theorem verify23899 : validBlock fastDb fastHints 38048 23899 5 = true := by rfl
theorem verify23904 : validBlock fastDb fastHints 38048 23904 6 = true := by rfl
theorem verify23910 : validBlock fastDb fastHints 38048 23910 7 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
