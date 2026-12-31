module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify22999 : validBlock fastDb fastHints 38048 22999 7 = true := by rfl
theorem verify23006 : validBlock fastDb fastHints 38048 23006 10 = true := by rfl
theorem verify23016 : validBlock fastDb fastHints 38048 23016 4 = true := by rfl
theorem verify23020 : validBlock fastDb fastHints 38048 23020 8 = true := by rfl
theorem verify23028 : validBlock fastDb fastHints 38048 23028 6 = true := by rfl
theorem verify23034 : validBlock fastDb fastHints 38048 23034 7 = true := by rfl
theorem verify23041 : validBlock fastDb fastHints 38048 23041 11 = true := by rfl
theorem verify23052 : validBlock fastDb fastHints 38048 23052 6 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
