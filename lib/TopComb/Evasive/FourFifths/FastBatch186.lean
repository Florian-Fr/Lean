module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify33044 : validBlock fastDb fastHints 38048 33044 29 = true := by rfl
theorem verify33073 : validBlock fastDb fastHints 38048 33073 128 = true := by rfl
theorem verify33201 : validBlock fastDb fastHints 38048 33201 128 = true := by rfl
theorem verify33329 : validBlock fastDb fastHints 38048 33329 128 = true := by rfl
theorem verify33457 : validBlock fastDb fastHints 38048 33457 128 = true := by rfl
theorem verify33585 : validBlock fastDb fastHints 38048 33585 128 = true := by rfl
theorem verify33713 : validBlock fastDb fastHints 38048 33713 128 = true := by rfl
theorem verify33841 : validBlock fastDb fastHints 38048 33841 128 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
