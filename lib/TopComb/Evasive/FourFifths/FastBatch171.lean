module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify28601 : validBlock fastDb fastHints 38048 28601 11 = true := by rfl
theorem verify28612 : validBlock fastDb fastHints 38048 28612 8 = true := by rfl
theorem verify28620 : validBlock fastDb fastHints 38048 28620 7 = true := by rfl
theorem verify28627 : validBlock fastDb fastHints 38048 28627 16 = true := by rfl
theorem verify28643 : validBlock fastDb fastHints 38048 28643 9 = true := by rfl
theorem verify28652 : validBlock fastDb fastHints 38048 28652 7 = true := by rfl
theorem verify28659 : validBlock fastDb fastHints 38048 28659 10 = true := by rfl
theorem verify28669 : validBlock fastDb fastHints 38048 28669 21 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
