module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify27640 : validBlock fastDb fastHints 38048 27640 10 = true := by rfl
theorem verify27650 : validBlock fastDb fastHints 38048 27650 3 = true := by rfl
theorem verify27653 : validBlock fastDb fastHints 38048 27653 16 = true := by rfl
theorem verify27669 : validBlock fastDb fastHints 38048 27669 13 = true := by rfl
theorem verify27682 : validBlock fastDb fastHints 38048 27682 13 = true := by rfl
theorem verify27695 : validBlock fastDb fastHints 38048 27695 9 = true := by rfl
theorem verify27704 : validBlock fastDb fastHints 38048 27704 8 = true := by rfl
theorem verify27712 : validBlock fastDb fastHints 38048 27712 7 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
