module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify40810 : validBlock fastDb fastHints 38048 40810 8 = true := by rfl
theorem verify40818 : validBlock fastDb fastHints 38048 40818 11 = true := by rfl
theorem verify40829 : validBlock fastDb fastHints 38048 40829 9 = true := by rfl
theorem verify40838 : validBlock fastDb fastHints 38048 40838 8 = true := by rfl
theorem verify40846 : validBlock fastDb fastHints 38048 40846 7 = true := by rfl
theorem verify40853 : validBlock fastDb fastHints 38048 40853 7 = true := by rfl
theorem verify40860 : validBlock fastDb fastHints 38048 40860 12 = true := by rfl
theorem verify40872 : validBlock fastDb fastHints 38048 40872 11 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
