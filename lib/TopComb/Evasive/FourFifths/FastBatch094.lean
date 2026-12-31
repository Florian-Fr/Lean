module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify21830 : validBlock fastDb fastHints 38048 21830 14 = true := by rfl
theorem verify21844 : validBlock fastDb fastHints 38048 21844 7 = true := by rfl
theorem verify21851 : validBlock fastDb fastHints 38048 21851 11 = true := by rfl
theorem verify21862 : validBlock fastDb fastHints 38048 21862 7 = true := by rfl
theorem verify21869 : validBlock fastDb fastHints 38048 21869 10 = true := by rfl
theorem verify21879 : validBlock fastDb fastHints 38048 21879 7 = true := by rfl
theorem verify21886 : validBlock fastDb fastHints 38048 21886 19 = true := by rfl
theorem verify21905 : validBlock fastDb fastHints 38048 21905 11 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
