module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify23058 : validBlock fastDb fastHints 38048 23058 6 = true := by rfl
theorem verify23064 : validBlock fastDb fastHints 38048 23064 10 = true := by rfl
theorem verify23074 : validBlock fastDb fastHints 38048 23074 6 = true := by rfl
theorem verify23080 : validBlock fastDb fastHints 38048 23080 4 = true := by rfl
theorem verify23084 : validBlock fastDb fastHints 38048 23084 8 = true := by rfl
theorem verify23092 : validBlock fastDb fastHints 38048 23092 4 = true := by rfl
theorem verify23096 : validBlock fastDb fastHints 38048 23096 8 = true := by rfl
theorem verify23104 : validBlock fastDb fastHints 38048 23104 7 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
