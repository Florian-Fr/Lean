module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify26853 : validBlock fastDb fastHints 38048 26853 8 = true := by rfl
theorem verify26861 : validBlock fastDb fastHints 38048 26861 10 = true := by rfl
theorem verify26871 : validBlock fastDb fastHints 38048 26871 10 = true := by rfl
theorem verify26881 : validBlock fastDb fastHints 38048 26881 9 = true := by rfl
theorem verify26890 : validBlock fastDb fastHints 38048 26890 9 = true := by rfl
theorem verify26899 : validBlock fastDb fastHints 38048 26899 12 = true := by rfl
theorem verify26911 : validBlock fastDb fastHints 38048 26911 10 = true := by rfl
theorem verify26921 : validBlock fastDb fastHints 38048 26921 8 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
