module

public import TopComb.Evasive.FourFifths.FastClauseData
public import TopComb.Evasive.FourFifths.FastHintData

@[expose] public section

namespace TopComb.Evasive.FourFifths.Certificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem verify21689 : validBlock fastDb fastHints 38048 21689 7 = true := by rfl
theorem verify21696 : validBlock fastDb fastHints 38048 21696 8 = true := by rfl
theorem verify21704 : validBlock fastDb fastHints 38048 21704 6 = true := by rfl
theorem verify21710 : validBlock fastDb fastHints 38048 21710 8 = true := by rfl
theorem verify21718 : validBlock fastDb fastHints 38048 21718 10 = true := by rfl
theorem verify21728 : validBlock fastDb fastHints 38048 21728 7 = true := by rfl
theorem verify21735 : validBlock fastDb fastHints 38048 21735 9 = true := by rfl
theorem verify21744 : validBlock fastDb fastHints 38048 21744 7 = true := by rfl
end TopComb.Evasive.FourFifths.Certificate
