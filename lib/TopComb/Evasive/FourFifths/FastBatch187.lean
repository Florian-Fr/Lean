module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify33969 : validBlock fastDb fastHints 38048 33969 128 = true := by rfl
theorem verify34097 : validBlock fastDb fastHints 38048 34097 128 = true := by rfl
theorem verify34225 : validBlock fastDb fastHints 38048 34225 128 = true := by rfl
theorem verify34353 : validBlock fastDb fastHints 38048 34353 128 = true := by rfl
theorem verify34481 : validBlock fastDb fastHints 38048 34481 128 = true := by rfl
theorem verify34609 : validBlock fastDb fastHints 38048 34609 128 = true := by rfl
theorem verify34737 : validBlock fastDb fastHints 38048 34737 128 = true := by rfl
theorem verify34865 : validBlock fastDb fastHints 38048 34865 128 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
