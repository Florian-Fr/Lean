module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify25624 : validBlock fastDb fastHints 38048 25624 9 = true := by rfl
theorem verify25633 : validBlock fastDb fastHints 38048 25633 13 = true := by rfl
theorem verify25646 : validBlock fastDb fastHints 38048 25646 15 = true := by rfl
theorem verify25661 : validBlock fastDb fastHints 38048 25661 21 = true := by rfl
theorem verify25682 : validBlock fastDb fastHints 38048 25682 12 = true := by rfl
theorem verify25694 : validBlock fastDb fastHints 38048 25694 14 = true := by rfl
theorem verify25708 : validBlock fastDb fastHints 38048 25708 10 = true := by rfl
theorem verify25718 : validBlock fastDb fastHints 38048 25718 9 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
