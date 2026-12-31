module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify25727 : validBlock fastDb fastHints 38048 25727 10 = true := by rfl
theorem verify25737 : validBlock fastDb fastHints 38048 25737 13 = true := by rfl
theorem verify25750 : validBlock fastDb fastHints 38048 25750 11 = true := by rfl
theorem verify25761 : validBlock fastDb fastHints 38048 25761 10 = true := by rfl
theorem verify25771 : validBlock fastDb fastHints 38048 25771 13 = true := by rfl
theorem verify25784 : validBlock fastDb fastHints 38048 25784 11 = true := by rfl
theorem verify25795 : validBlock fastDb fastHints 38048 25795 13 = true := by rfl
theorem verify25808 : validBlock fastDb fastHints 38048 25808 12 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
