module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify41051 : validBlock fastDb fastHints 38048 41051 22 = true := by rfl
theorem verify41073 : validBlock fastDb fastHints 38048 41073 19 = true := by rfl
theorem verify41092 : validBlock fastDb fastHints 38048 41092 12 = true := by rfl
theorem verify41104 : validBlock fastDb fastHints 38048 41104 14 = true := by rfl
theorem verify41118 : validBlock fastDb fastHints 38048 41118 26 = true := by rfl
theorem verify41144 : validBlock fastDb fastHints 38048 41144 8 = true := by rfl
theorem verify41152 : validBlock fastDb fastHints 38048 41152 40 = true := by rfl
theorem verify41192 : validBlock fastDb fastHints 38048 41192 49 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
